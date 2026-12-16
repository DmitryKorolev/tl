/- Local and remote sharing, quarantine, and sync posture. -/
import Tl.Cli.Commands.Shared
import Tl.Sync.Remote

namespace Tl.Cli

open Tl.Store
open Tl.Kernel
open Tl.Format
open Tl.Crdt
open Lean (Json)

/-- The freshness window after which `ready` nudges to sync (ADR-0011 §2):
    a generous default — sync is opt-in (`--sync`), this only reminds. -/
def syncStaleWindowMs : Nat := 60 * 60 * 1000

/-- The plain stderr line emitted right before `tl sync`'s network leg, so an
    interactive sync over a slow remote is not silent. A one-shot notice, not a
    spinner or a timer; the resolved remote name interpolated for context. -/
def remoteSyncNotice (remote : String) : String :=
  s!"syncing with remote '{remote}'…"

/-- The process-global sink the remote-leg progress notice fires into. The
    default prints the sanitized notice to stderr (the remote name is
    attacker-influenceable git-config data, and this bypasses `Main`'s stderr
    chokepoint). An `IO.Ref` so an in-process embedder — the test harness —
    can install a silent or recording sink instead of spraying notices onto
    the developer's terminal. -/
initialize syncProgressSink : IO.Ref (String → IO Unit) ←
  IO.mkRef (fun remote => IO.eprintln s!"tl: {sanitizeSingle (remoteSyncNotice remote)}")

/-- Reconcile with the local ref. In full mode, also reconcile with the remote,
    absorb the remote's additions, and record the last remote sync for
    `doctor` and `ready` (ADR-0016). Shared by `cmdSync` and the `--sync` flag. -/
def performSync (d : Dirs) (localOnly : Bool := false) :
    TlM (Tl.Sync.LocalOutcome × Tl.Sync.RemoteOutcome × List String) := do
  -- stealth (ADR-0001 §7): never publish or push. Explicit `tl sync` fails closed
  -- earlier (`cmdSync`); the best-effort `--sync`/`--verify` brackets funnel here,
  -- so short-circuiting to a no-op note keeps *every* sharing path off the ref and
  -- the remote — a single chokepoint rather than a guard per write verb.
  if ← isStealth d then
    return ({ ran := false, published := false, absorbed := [], tip := none },
            { ran := false, remote := "", pushed := false, pulled := false, tip := none },
            [s!"sync skipped: stealth repo — local-only, never shared (remove `{d.stealthDisplayPath}` to un-stealth)"])
  let own ← loadReplica d
  let ownId := own.map (·.id)
  -- Only full sync may hydrate promised Git objects in a partial clone.
  let l ← Tl.Sync.syncLocal d ownId (allowLazyFetch := !localOnly)
  -- announce the remote leg before the (possibly multi-second) network
  -- fetch/push, via the installed `syncProgressSink`. The notice fires only when
  -- a remote resolves; stdout JSON stays a single atomic object (progress is
  -- stderr-only in the default sink).
  let r ← if !localOnly && l.ran then Tl.Sync.syncRemote d (announce := fun remote => do
            (← syncProgressSink.get) remote)
          else pure { ran := false, remote := "", pushed := false, pulled := false, tip := none }
  -- a second local leg after a remote that ran materializes what the fetch added
  -- (it can pull a new replica). Best-effort — the push already succeeded, so
  -- never fail here; a failure self-heals on the next read's refresh. Fold its
  -- absorb into the reported local outcome so a remote-pulled replica is not
  -- silently dropped from `absorbed`; disclose a failure (loud-not-silent).
  let (l, pnotes) ← if r.ran then
      (try
        let l2 ← Tl.Sync.syncLocal d ownId (allowLazyFetch := true)
        pure ({ l with absorbed := (l.absorbed ++ l2.absorbed).eraseDups, tip := l2.tip, incomplete := l2.incomplete }, ([] : List String))
       catch e => pure (l, [s!"reconciled with the remote, but materializing the pulled changes locally failed ({e.message}) — the next read or `tl sync --local` will catch up"]))
    else pure (l, [])
  -- record last-sync only when the remote leg actually reconciled: lastSync means
  -- "last reconciled with the remote", so a local-only sync (no remote, or a
  -- remote added later) must not mark the view clean-vs-remote (a false-clean source).
  if r.ran then
    let now ← liftSys (fun e => .mk' .internal s!"{e}") nowMs
    try storeLastSync d now r.tip catch _ => pure ()
  return (l, r, if l.incomplete then Tl.Sync.incompleteRefreshMessage :: pnotes else pnotes)

/-- The local-only sync posture (no remote contact): the resolved upstream name
    (git config), the last-sync time, and how many `refs/tl/log` commits the local
    ref sits ahead of that last sync (unpushed). The live *behind* count needs the
    remote, so it is `--sync`'s job (sync then read), not this. -/
structure SyncPosture where
  upstream : Option String
  lastSyncMs : Option Nat
  ahead : Nat

/-- This replica's own-segment ops written since the last sync: lines (= ops) in
    `.tl/log/<own>.jsonl` on disk now, minus those in that segment at the synced
    ref tip. Both local (a fs read + a `cat-file`), no network — and it counts the
    *segment* ops, so it is correct in the main worktree too (where writes don't
    advance `refs/tl/log` until a sync, so a commit-based count reads a false 0). -/
private def ownOpsSince (d : Dirs) (own : String) (syncedTip : Option String) : TlM Nat := do
  let (segs, _) ← readSegments d
  let localLines := (segs.find? (·.replicaId == own)).elim 0 (fun sd => (completeLines sd.bytes).length)
  -- ops in the own segment at the synced tip; 0 when that sync left no ref (an
  -- empty / first sync) — then all local ops are unsynced, never a false 0.
  let syncedLines ← match syncedTip with
    | some t => pure (((← Tl.Sync.readRefAt d t).find? (·.replicaId == own)).elim 0
        (fun sd => (completeLines sd.bytes).length))
    | none => pure 0
  -- Nat subtraction clamps to 0 if the synced ref held more own-segment lines
  -- than disk — only possible under same-replica-id divergence, which ADR-0007
  -- rules out; the clamp is then a safe "not ahead" rather than a wrong count.
  return localLines - syncedLines

def syncPostureOf (d : Dirs) : TlM SyncPosture := do
  let upstream ← Tl.Sync.resolveRemote d
  let ls ← loadLastSync d
  let own := (← loadReplica d).map (·.id)
  let ahead ← match ls, own with
    | some (_, syncedTip), some o => ownOpsSince d o syncedTip
    | _, _ => pure 0  -- never synced ⇒ the "never synced" message/advisory covers it
  return { upstream, lastSyncMs := ls.map (·.1), ahead }

/-- `ready`'s staleness advisory from the local posture (`now` = the view clock).
    `none` ⇒ no advisory. Fires only with a configured remote, and reports the
    first applicable reason: never-synced, unsynced local changes, or a stale
    last-sync. -/
def stalenessMsg (p : SyncPosture) (now : Nat) : Option String :=
  match p.upstream with
  | none => none
  | some name =>
    match p.lastSyncMs with
    | none => some s!"view may be stale — never synced with '{name}'; run `tl sync` (or rerun with --sync)"
    | some ms =>
      if p.ahead > 0 then some s!"view may be stale — {p.ahead} local change(s) since last sync; run `tl sync`"
      else if now - ms > syncStaleWindowMs then some s!"view may be stale — last synced {(now - ms) / 60000}m ago; run `tl sync`"
      else none

def cmdQuarantine (dirOverride : Option String) (rid : String) (line : Nat)
    (expected actor : String) : TlM CmdOut := do
  let d ← discover dirOverride
  let (replica, changed) ← quarantineLine d rid line expected actor
  let notes ← Tl.Sync.autoSyncLocal d replica (usePublishMarker := false)
  let outcome := if changed then "recorded" else "already-recorded"
  return { data := Json.mkObj [("segment", .str rid), ("line", jnum line),
             ("sha256", .str expected.toLower), ("outcome", .str outcome)],
           human := s!"Quarantine {outcome} for {rid}.jsonl line {line}. Original bytes retained.", notes }

/-- `tl sync`: reconcile through the shared `refs/tl/log` — the local-first leg
    (ADR-0016 §1: publish the own segment, absorb same-machine siblings), then
    the remote leg (ADR-0001 §5: fetch → union → push) when one is configured.
    The `--json` `data` carries one leg-result object per leg; `remote` is null
    outside a git repo. A skipped remote leg reports `local-only` for an
    explicit local sync and `no-upstream` when no remote is configured. -/
def cmdSync (dirOverride : Option String) (localOnly : Bool) : TlM CmdOut := do
  let d ← discover dirOverride
  -- stealth (ADR-0001 §7): fail closed rather than silently no-op, so a stealth
  -- repo never leaks and the user learns how to un-stealth (the `code` is stable).
  if ← isStealth d then
    let command := if localOnly then "tl sync --local" else "tl sync"
    throw { code := .stealthMode
            message := s!"this is a stealth repo (`tl init --stealth`): task state is local-only and never shared, so sync is disabled — to start sharing, remove the stealth marker `{d.stealthDisplayPath}` and run `{command}`; the conversion migrates nothing (ids and history are unchanged — see `{d.readmeDisplayPath}`)"
            context := [] }
  let (l, r, pnotes) ← performSync d localOnly
  let localLeg : Json :=
    if l.ran then
      Json.mkObj
        [("ran", Json.bool true), ("published", Json.bool l.published),
         ("absorbed", Json.arr (l.absorbed.map Json.str).toArray),
         ("tip", l.tip.elim Json.null Json.str)]
    else Json.mkObj [("ran", Json.bool false)]
  let remoteLeg : Json :=
    if !l.ran then Json.null  -- no git repo ⇒ no transport at all
    else if r.ran then
      Json.mkObj
        [("ran", Json.bool true), ("remote", Json.str r.remote),
         ("pushed", Json.bool r.pushed), ("pulled", Json.bool r.pulled),
         ("tip", r.tip.elim Json.null Json.str)]
    else Json.mkObj [("ran", Json.bool false),
      ("reason", Json.str (if localOnly then "local-only" else "no-upstream"))]
  let data := Json.mkObj [("local", localLeg), ("remote", remoteLeg)]
  let human :=
    if !l.ran then
      "not a git repository — tl shares through refs/tl/log; run inside a git repo"
    else
      let localPart :=
        (if l.incomplete then "local refresh incomplete" else if l.published then "published your changes" else "already up to date")
        ++ (if l.absorbed.isEmpty then "" else s!"; absorbed {l.absorbed.length} sibling(s)")
      let remotePart :=
        if localOnly then "; shared locally only"
        else if !r.ran then "; no remote configured (no-upstream) — shared locally only"
        else
          let pushed := if r.pushed then "pushed" else "nothing to push"
          let pulled := if r.pulled then ", pulled remote changes" else ""
          s!"; remote '{r.remote}': {pushed}{pulled}"
      s!"Synced: {localPart}{remotePart}"
  return { data, human, notes := pnotes }

end Tl.Cli
