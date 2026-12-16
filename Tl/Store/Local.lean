/-
`Tl.Store.Local` — the `.tl/local/` files: replica id and clock (ADR-0007,
ADR-0012; the file-persistence wiring the codebase map schedules "with the
Store").

Recovery rules are the pinned ones (ADR-0007 §HLC / ADR-0012): an absent
replica id with state present auto-mints on the write path (a byte-copied
working tree is a new replica); an absent clock file reseeds — under the
mutation lock, in `Tl/Store/Lock.lean` — from `max(max HLC over every local
segment, now())`; a corrupt/unreadable file never silently reseeds or
re-mints, it fails closed (`corrupt-replica` / `corrupt-clock` with
`reason: "unreadable"`) with the remove-and-rerun fix in the message. HLC
saturation is `corrupt-clock` with `reason: "saturated"` and its own message
(removing the file cannot clear range exhaustion).

Replica minting draws 64 bits from the shim's OS CSPRNG (`Sys.entropy`) —
closing the recorded `IO.rand` defect (ADR-0019); `Replica.valid` is the
strengthened canonical check (exact width, canonical chars, 64-bit range).
-/
import Tl.Store.HeldLock
import Tl.Clock.Hlc
import Tl.Clock.Replica
import Tl.Format.Crockford
import Std.Time
import Tl.Format.Time

namespace Tl.Store

open Tl.Clock
open Tl.Format

/-- Wall-clock ms since the Unix epoch (clamped at zero — a pre-epoch system
    clock yields the epoch rather than wrapping). -/
def nowMs : IO Nat := do
  let t ← Std.Time.Timestamp.now
  let ms := t.toMillisecondsSinceUnixEpoch.toInt
  return (max ms 0).toNat

/-- The requested civil date's local UTC offset in minutes (local = UTC + offset),
    used only to resolve a bare `--until <date>` to *local* start-of-day — the
    one deliberate local-time use in an otherwise UTC-pure system (ADR-0010).
    `TL_UTC_OFFSET` (signed minutes) overrides, making the date path
    deterministic for tests and pinnable for a fixed-offset deployment.
    Best-effort: an absent/unreadable timezone database (or unparsable override)
    falls back to `0` (UTC) rather than failing the command. -/
def localOffsetMinutes (year month day : Nat) : IO Int := do
  match ← IO.getEnv "TL_UTC_OFFSET" with
  | some raw => return (raw.trimAscii.toString.toInt?.getD 0)
  | none =>
    match ← (do
      let midnight := Tl.Format.Time.startOfDayUtcMs 0 year month day
      let tm := Std.Time.Timestamp.ofMillisecondsSinceUnixEpoch (.ofInt midnight)
      let wall := Std.Time.PlainDateTime.ofWallTime (tm.toWallTime .zero)
      let rules ← Std.Time.Database.defaultGetLocalZoneRules
      pure ((Std.Time.DateTime.ofPlainDateTime wall rules).offset.second.val / 60)).toBaseIO with
    | .ok m => return m
    | .error _ => return 0

private def fileContents (d : Dirs) (rel : String) : TlM (Option String) := do
  let r ← (Sys.withFd d.base rel 0 Sys.readAll).toBaseIO
  match r with
  | .ok bytes =>
    match String.fromUTF8? bytes with
    | some s => return some s
    | none => return some ""  -- not UTF-8: surface as corrupt via the caller's parse
  | .error e =>
    match Sys.errnoOf e with
    | some "ENOENT" => return none
    | _ => throw (mapSysError rel e)

/-- Atomically replace a small `.tl/local` file: write a `.tmp` sibling
    (no-follow), fsync it, then `rename` over the target (ADR-0015 §3 — the
    atomic-replace pattern, so a crash mid-write never leaves a torn
    clock/replica that would read as corrupt and wedge every later command).
    The temp open is no-follow; `rename` replaces a symlink at the target name
    rather than following it. Note: `rename` follows symlinks in the intermediate
    path components — it is not a per-component no-follow like `Sys.openNoFollow`.
    Intermediate-component safety here rests on the temp open below having just
    validated the identical sibling parent directory no-follow
    microseconds earlier — a swapper would need mid-call write access to the
    already-validated tree. A `renameat`-based no-follow shim would close even that
    window (ADR-0015 §6); the residual is accepted as tiny. -/
def writeLocalBytes (d : Dirs) (rel : String) (content : ByteArray)
    (syncMechanism : Sys.SyncMechanism := Sys.sync) : TlM Unit := do
  -- a per-call CSPRNG temp suffix so concurrent lock-free writers never collide
  -- on one `.tmp` inode (the read-time `ref-mark` refresh writes here without
  -- the mutation lock — ADR-0016 §3); harmless for the under-lock callers
  -- (clock/replica), matching `Tl.Sync.writeForeignSegment`'s discipline. Unlike
  -- `mintStamps`/`mintReplica` (which throw on a short entropy read — a nonce/replica
  -- must be full-width), a short read here only shortens a transient temp name:
  -- non-fatal (no `O_EXCL`, but the atomic rename and unique-per-call suffix still
  -- hold, no panic), so it is deliberately tolerated, not checked.
  let entropy ← liftSys (fun e => .mk' .internal s!"entropy unavailable: {e}") (Sys.entropy 8)
  let tmpRel := rel ++ "." ++ toCrockford (Sys.natOfBytesBE entropy) 13 ++ ".tmp"
  let fd ← liftSys (mapSysError tmpRel) (Sys.openNoFollow d.base tmpRel
    (Sys.flagCreate ||| Sys.flagWrite ||| Sys.flagTruncate))
  try
    liftSys (mapSysError tmpRel) do
      try
        Sys.writeAll fd content
        Sys.syncBestEffortWith syncMechanism fd
      finally
        Sys.close fd
  catch e =>
    -- Once the open succeeded this invocation owns the transient sibling. A
    -- write, barrier, or close failure is before this temp's rename, so remove
    -- it before propagating; retrying ENOSPC must not consume still more space.
    -- This says nothing about an earlier own-segment append in the transaction.
    let _ ← (IO.FS.removeFile (d.absOf tmpRel)).toBaseIO
    throw e
  match ← (IO.FS.rename (d.absOf tmpRel) (d.absOf rel)).toBaseIO with
  | .ok _ => Sys.afterStorageWrite .replace rel
  | .error e =>
    -- a failed replace must not strand the uniquely-named temp (CSPRNG suffixes
    -- mean a persistent failure would otherwise pile up a new file per attempt)
    let _ ← (IO.FS.removeFile (d.absOf tmpRel)).toBaseIO
    throw (mapSysError rel e)

private def writeLocalFile (d : Dirs) (rel content : String)
    (syncMechanism : Sys.SyncMechanism := Sys.sync) : TlM Unit :=
  writeLocalBytes d rel content.toUTF8 syncMechanism

/-- Write the generated primer at its fixed housekeeping path. Callers that replace authoritative segments use the refresh-locked segment writer. -/
def writePrimer (d : Dirs) (text : String) : TlM Unit :=
  writeLocalFile d (d.tlRel ++ "/README.md") text

def writeSelfIgnore (d : Dirs) (_held : MutationLock d) : TlM Unit :=
  writeLocalFile d (d.tlRel ++ "/.gitignore") "*\n"

def writeCacheContents (d : Dirs) (text : String) : TlM Unit :=
  writeLocalFile d d.relCache text

def writeListingCache (d : Dirs) (text : String) : TlM Unit :=
  writeLocalFile d (d.relCache ++ ".listing") text

/-- Load `.tl/local/replica`. Absent → `none` (the write path auto-mints,
    ADR-0012); present but not a canonical 13-char id → `corrupt-replica`. -/
def loadReplica (d : Dirs) : TlM (Option Replica) := do
  match ← fileContents d d.relReplica with
  | none => return none
  | some raw =>
    let id := raw.trimAscii.toString
    let r : Replica := ⟨id⟩
    unless r.valid do
      throw { code := .corruptReplica
              message := s!"{d.relReplica} does not hold a canonical 13-char replica id (got '{id}') — remove the file and rerun; tl mints a fresh replica id on the next write"
              context := [("path", .str d.relReplica)] }
    return some r

/-- Mint a fresh replica id from 64 OS-CSPRNG bits and persist it. -/
def mintReplica (d : Dirs) (_held : MutationLock d) : TlM Replica := do
  let bytes ← liftSys (fun e => .mk' .internal s!"entropy unavailable: {e}") (Sys.entropy 8)
  unless bytes.size == 8 do
    throw (.mk' .internal
      "the entropy source returned a short read — this is a bug in tl; please report it")
  let r := Replica.ofNat (Sys.natOfBytesBE bytes)
  writeLocalFile d d.relReplica (r.id ++ "\n")
  return r

/-- The write path's replica: load, or auto-mint when absent with state
    present (ADR-0012 — a byte-copied `.tl/` is a new replica). -/
def loadOrMintReplica (d : Dirs) (held : MutationLock d) : TlM Replica := do
  match ← loadReplica d with
  | some r => return r
  | none => mintReplica d held

/-- Load `.tl/local/clock`. Absent → `none` (the locked write path reseeds
    from the segments' max, ADR-0007); unreadable → `corrupt-clock` with the
    remove-and-rerun fix (deliberate manual step — a silent reseed would mask
    whatever damaged the file). -/
def loadClock (d : Dirs) : TlM (Option Hlc) := do
  match ← fileContents d d.relClock with
  | none => return none
  | some raw =>
    match Hlc.ofHex? raw.trimAscii.toString with
    | some h => return some h
    | none =>
      throw { code := .corruptClock
              message := s!"{d.relClock} does not hold a 16-hex clock value — remove the file and rerun; tl reseeds safely from the log's own timestamps"
              context := [("path", .str d.relClock), ("reason", .str "unreadable")] }

/-- Persist the clock (the *persist clock* step of the ADR-0015 §1 critical
    section — always after the appended records are fsynced). -/
def persistClock (d : Dirs) (_held : MutationLock d) (h : Hlc)
    (syncMechanism : Sys.SyncMechanism := Sys.sync) : TlM Unit :=
  writeLocalFile d d.relClock (h.toHex ++ "\n") syncMechanism

/-- The ref-refresh marker (ADR-0016 §3): the `refs/tl/log` OID this working
    copy has already materialized siblings from. Absent (never refreshed) or
    unreadable → `none`, which makes the next read re-materialize — safe, since
    the materialized content is a pure function of the ref OID. -/
-- Version 3 invalidates refresh markers written for incomplete materializations.
def loadRefMark (d : Dirs) : TlM (Option String) := do
  match ← fileContents d d.relRefMark with
  | some raw =>
    match raw.trimAscii.toString.splitOn " " with
    | ["3", oid] => return some oid
    | _ => return none
  | none => return none

/-- Record the ref OID just materialized (atomic-replace like the other
    `.tl/local` files). The caller decides whether a failure is fatal: a read
    treats it as best-effort, an explicit `sync` lets it surface. -/
def storeRefMark (d : Dirs) (_held : RefreshLock d) (oid : String) : TlM Unit :=
  writeLocalFile d d.relRefMark ("3 " ++ oid ++ "\n")

/-- The auto-sync publish marker `2 <tip> <ownLen> <ownHash>` (see `relSyncPub`):
    the ref OID our own segment is published into, with that segment's byte
    length and `ByteArray.hash` at publish time. Absent or unparsable → `none`
    (the next reconcile runs the full path and re-records it). -/
def loadSyncPub (d : Dirs) : TlM (Option (String × Nat × UInt64)) := do
  match ← fileContents d d.relSyncPub with
  | none => return none
  | some raw =>
    match raw.trimAscii.toString.splitOn " " with
    | ["2", tip, lenS, hashS] =>
      match lenS.toNat?, hashS.toNat? with
      | some len, some h => return some (tip, len, h.toUInt64)
      | _, _ => return none
    | _ => return none

/-- Record the publish marker (atomic-replace, best-effort like the ref-mark).
    Auto-publication compares the recorded tip and own-segment fingerprint.
    Explicit sync checks the foreign materialization regardless of this marker. -/
def storeSyncPub (d : Dirs) (_held : RefreshLock d) (oid : String) (ownBytes : ByteArray) : TlM Unit :=
  writeLocalFile d d.relSyncPub s!"2 {oid} {ownBytes.size} {ByteArray.hash ownBytes}\n"

/-- The last-sync marker `(ms, tip)` (see `relLastSync`): when this clone last
    ran `tl sync` and the `refs/tl/log` tip it left. Absent/unparsable → `none`
    ("never synced"). `tip` is `none` when the marker records `-`. -/
def loadLastSync (d : Dirs) : TlM (Option (Nat × Option String)) := do
  match ← fileContents d d.relLastSync with
  | none => return none
  | some raw =>
    match raw.trimAscii.toString.splitOn " " with
    | [msS, tip] =>
      match msS.toNat? with
      | some ms => return some (ms, if tip == "-" then none else some tip)
      | none => return none
    | _ => return none

/-- Record the last-sync marker (atomic-replace, best-effort like the other
    `.tl/local` markers). Written only after a sync completes. -/
def storeLastSync (d : Dirs) (ms : Nat) (tip : Option String) : TlM Unit :=
  writeLocalFile d d.relLastSync s!"{ms} {tip.getD "-"}\n"

/-- Whether this state is stealth (ADR-0001 §7): the `.tl/local/stealth` marker
    is present. While stealth, sharing is disabled (`tl sync` fails closed and
    auto-sync never publishes); reads are unaffected. -/
def isStealth (d : Dirs) : TlM Bool := do
  -- a present marker ⇒ stealth; absent (ENOENT ⇒ `none`) ⇒ not. A present-but-
  -- unreadable marker (e.g. a directory at the path, a permission error) errs
  -- toward stealth — on doubt, never share (fail-safe for a privacy mode).
  try return (← fileContents d d.relStealth).isSome
  catch _ => return true

/-- Mark this state stealth (write the `.tl/local/stealth` marker, atomic-replace
    like the other `.tl/local` markers). Written only by `tl init --stealth` at
    creation; removing the marker (then `tl sync`) un-stealths. -/
def markStealth (d : Dirs) (_held : MutationLock d) : TlM Unit :=
  writeLocalFile d d.relStealth "1\n"

/-- The `corrupt-clock` saturation error (ADR-0007: removing the clock file
    cannot clear range exhaustion — the reseed re-derives the same near-max
    value from the segments). -/
def saturatedClock (detail : String) : Tl.Error :=
  { code := .corruptClock
    message := s!"the clock's 48-bit physical range is exhausted ({detail}) — removing the clock file (local/clock in the state directory) will not help; check the system clock, or find and repair the segment carrying a near-max HLC (a broken or hostile writer put it there)"
    context := [("reason", .str "saturated")] }

end Tl.Store
