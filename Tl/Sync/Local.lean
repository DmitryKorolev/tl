/-
`Tl.Sync.Local` — the local-first leg of `tl sync` (ADR-0016 §1/§6 step 2).

This is the same-machine transport: linked worktrees of one repo share
`refs/tl/log` (git keeps it in the common `.git`, like `refs/heads`), while
each keeps its own gitignored `.tl/` (own replica-id, clock, segment —
ADR-0012). So the local leg, with no remote at all, is what lets
worktree-per-agent setups see each other.

It does two things against the shared ref, both idempotent:

  1. Publish — union this replica's own segment into the ref and compare-and-set
     `update-ref`. The union is canonicalized (`Merge`), so a sync with nothing
     new is a byte-for-byte no-op detected up front (no churn commit). A lost
     CAS race (a sibling moved the ref first) re-reads and retries. Tree
     entries the transport does not recognize are re-emitted verbatim into
     the published commit (ADR-0008 transport preserve-unknown) — never
     dropped, never a publish trigger by themselves.
  2. Absorb — materialize the *other* replicas' segments from the ref into
     `.tl/log/` by the atomic temp-file + rename writeback (ADR-0015 §3),
     never rename over the own segment. Missing same-replica lines from a
     copied working directory are recovered by a locked append.

The ordinary unique-replica path takes no mutation lock. Same-replica recovery
uses the mutation lock to reread and append; foreign-cache writeback stays
serialized with marker publication, and CAS is the cross-worktree serialization. The remote
`fetch → union → push` leg (ADR-0001 §5) layers on top of these primitives and
is a separate increment. Tested I/O shell; no Mathlib.
-/
import Tl.Sync.Merge
import Tl.Sync.Recovery
import Tl.Sync.Ref
import Tl.Store.Local
import Tl.Format.Crockford

namespace Tl.Sync

open Tl.Store
open Tl.Format

/-- What a local-leg reconcile did, for the command echo and the tests. -/
structure LocalOutcome where
  /-- Did the leg run? (False outside a git repo — no shared ref transport.) -/
  ran : Bool
  /-- Did this replica's own ops actually move the ref? -/
  published : Bool
  /-- Replica ids whose bytes changed through foreign writeback or own recovery. -/
  absorbed : List String
  incomplete : Bool := false
  /-- The resulting `refs/tl/log` tip. `none` when `ran` is false, or when
      the ref does not exist yet and this run published nothing into it —
      nothing new to publish, or no readable local replica to publish from
      (the no-publish reconcile path). -/
  tip : Option String
deriving Repr, Inhabited

/-- A linear walk of two replica-id-sorted segment lists: equal iff every
    replica id carries byte-identical content, where an absent id and a
    present-but-empty one are equal (an empty segment is no content — the
    previous `segBytesOf` defaulted an absent id to `ByteArray.empty`). Fuel is
    `|a| + |b|`; the zero arm is dead. -/
private def segsEquivGo : Nat → List SegmentData → List SegmentData → Bool
  | _, [], ys => ys.all (·.bytes == ByteArray.empty)
  | _, x :: xs, [] => (x :: xs).all (·.bytes == ByteArray.empty)
  | 0, _ :: _, _ :: _ => true
  | fuel + 1, x :: xs, y :: ys =>
    if x.replicaId == y.replicaId then (x.bytes == y.bytes) && segsEquivGo fuel xs ys
    else if decide (x.replicaId ≤ y.replicaId) then
      (x.bytes == ByteArray.empty) && segsEquivGo fuel xs (y :: ys)
    else (y.bytes == ByteArray.empty) && segsEquivGo fuel (x :: xs) ys

/-- Do two segment sets carry byte-identical content per replica id? The union
    is canonicalized (`Merge`), so equal line-sets are equal bytes — this makes
    "nothing to publish" an exact, cheap check rather than a fold comparison.
    Sort each side by replica id once, then walk in lockstep — O(S log S),
    where the previous shape paid `eraseDups` plus a `find?` per id (Θ(S²)). -/
def segsEquiv (a b : List SegmentData) : Bool :=
  let le := fun (x y : SegmentData) => decide (x.replicaId ≤ y.replicaId)
  segsEquivGo (a.length + b.length) (a.mergeSort le) (b.mergeSort le)

/-- Materialize a foreign replica's segment into `.tl/log/<rid>.jsonl` by an
    atomic temp-file + rename (ADR-0015 §3, ADR-0016 §1). The caller guarantees
    `replicaId` is not the own replica. The temp name carries CSPRNG bytes so
    each replacement has a fresh temp path;
    the log dir is created no-follow first, the temp open is no-follow, and the
    `rename` replaces the target name atomically (raw bytes, never a lossy
    String round-trip — a foreign segment may not be valid UTF-8). -/
private def writeForeignSegment (d : Dirs) (_held : RefreshLock d) (replicaId : String) (bytes : ByteArray)
    (syncMechanism : Sys.SyncMechanism := Sys.sync) : TlM Unit := do
  liftSys (mapSysError d.relLog) (Sys.mkdirNoFollow d.base d.relLog)
  let entropy ← liftSys (fun e => .mk' .internal s!"entropy unavailable: {e}") (Sys.entropy 8)
  let rel := d.relSegment replicaId
  let tmpRel := rel ++ "." ++ toCrockford (Sys.natOfBytesBE entropy) 13 ++ ".tmp"
  let fd ← liftSys (mapSysError tmpRel) (Sys.openNoFollow d.base tmpRel
    (Sys.flagCreate ||| Sys.flagWrite ||| Sys.flagTruncate))
  try
    liftSys (mapSysError tmpRel) do
      try
        Sys.writeAll fd bytes
        Sys.syncBestEffortWith syncMechanism fd
      finally
        Sys.close fd
  catch e =>
    let _ ← (IO.FS.removeFile (d.absOf tmpRel)).toBaseIO
    throw e
  match ← (IO.FS.rename (d.absOf tmpRel) (d.absOf rel)).toBaseIO with
  | .ok _ => Sys.afterStorageWrite .replace rel
  | .error e =>
    let _ ← (IO.FS.removeFile (d.absOf tmpRel)).toBaseIO
    throw (mapSysError rel e)

/-- Install a seed under both locks: refresh excludes a foreign rewrite and mutation
    serializes the install with changes to the worktree's authoritative state. -/
def installSeedSegment (d : Dirs) (refresh : RefreshLock d) (mutation : MutationLock d)
    (replicaId : String) (bytes : ByteArray)
    (syncMechanism : Sys.SyncMechanism := Sys.sync) : TlM Unit := do
  let old ← readSegment d replicaId
  if old.isEmpty then writeForeignSegment d refresh replicaId bytes syncMechanism
  else if old != bytes then
    let missing := recoveryDelta (completeLines old) (completeLines bytes)
    unless missing.isEmpty do
      appendSegmentRawLocked d mutation replicaId missing old syncMechanism

inductive SegmentAction where
  | recover | replace | keep

structure SegmentPlan where
  replicaId : String
  action : SegmentAction
  previous : ByteArray
  incoming : ByteArray

def planSegment (own : Option String) (disk : Option ByteArray) (s : SegmentData) : SegmentPlan :=
  let previous := disk.getD ByteArray.empty
  let action := if own == some s.replicaId then .recover
    else if previous == s.bytes || (own.isNone && disk.isSome) then .keep
    else .replace
  ⟨s.replicaId, action, previous, s.bytes⟩

/-- The snapshot after successful I/O. Concurrent own appends can add more lines. -/
def SegmentPlan.resultLines (p : SegmentPlan) : List ByteArray :=
  match p.action with
  | .replace => completeLines p.incoming
  | .keep => completeLines p.previous
  | .recover => completeLines p.previous ++
      recoveryDelta (completeLines p.previous) (completeLines p.incoming)

def SegmentPlan.complete (p : SegmentPlan) : Bool :=
  match p.action with
  | .replace | .recover => true
  | .keep => p.previous == p.incoming ||
      (recoveryDelta (completeLines p.previous) (completeLines p.incoming)).isEmpty

def mayMarkRefresh (plans : List SegmentPlan) : Bool := plans.all SegmentPlan.complete

theorem mayMarkRefresh_contains (plans : List SegmentPlan) (allowed : mayMarkRefresh plans)
    (p : SegmentPlan) (member : p ∈ plans) (line : ByteArray) (received : line ∈ completeLines p.incoming) :
    line ∈ p.resultLines := by
  have ok := List.all_eq_true.mp allowed p member
  cases action : p.action with
  | replace => simpa only [SegmentPlan.resultLines, action] using received
  | recover =>
    simp only [SegmentPlan.resultLines, action]
    exact (recoveryDelta_append_iff _ _ _).mpr (List.mem_append_right _ received)
  | keep =>
    simp only [SegmentPlan.complete, action, Bool.or_eq_true, List.isEmpty_iff] at ok
    simp only [SegmentPlan.resultLines, action]
    obtain same | covered := ok
    · have eq : p.previous = p.incoming := ByteArray.ext (eq_of_beq
        (show (p.previous.data == p.incoming.data) = true from same))
      exact eq ▸ received
    · apply Classical.byContradiction
      intro absent
      have h := (recoveryDelta_mem_iff _ _ line).mpr ⟨received, absent⟩
      rw [covered] at h
      exact List.not_mem_nil h

def planSegments (own : Option String) (localSegs final : List SegmentData) :=
  let disk := localSegs.foldl (fun index s => index.insert s.replicaId s.bytes)
    ({} : Std.HashMap String ByteArray)
  final.map fun s => planSegment own disk[s.replicaId]? s

/-- Every received line has a place in the materialization for its own replica.
    The union can carry additional unpublished lines. -/
theorem markedRefresh_contains_ref (own : Option String) (disk ref : List SegmentData)
    (allow : mayMarkRefresh (planSegments own disk (unionSegments ref disk)))
    (rid : String) (line : ByteArray) (received : line ∈ completeLines (replicaBytes ref rid)) :
    ∃ p ∈ planSegments own disk (unionSegments ref disk), p.replicaId = rid ∧ line ∈ p.resultLines := by
  have merged := (unionSegments_mem_iff ref disk rid line).mpr (Or.inl received)
  unfold replicaBytes at merged
  cases found : (unionSegments ref disk).find? (fun s => s.replicaId == rid) with
  | none =>
    rw [found] at merged
    exact False.elim (List.not_mem_nil (show line ∈ [] from merged))
  | some s =>
    rw [found] at merged
    let index := disk.foldl (fun (m : Std.HashMap String ByteArray) seg => m.insert seg.replicaId seg.bytes) {}
    let plan := planSegment own index[s.replicaId]? s
    have member : plan ∈ planSegments own disk (unionSegments ref disk) :=
      List.mem_map.mpr ⟨s, List.mem_of_find?_eq_some found, rfl⟩
    have name : (s.replicaId == rid) = true := List.find?_some (p := fun seg : SegmentData => seg.replicaId == rid) found
    exact ⟨plan, member, eq_of_beq name,
      mayMarkRefresh_contains _ allow plan member line merged⟩

def incompleteRefreshMessage : String :=
  "the replica ID is missing and existing segments still lack shared lines — run `tl init` to establish a replica, then `tl sync` to recover the shared lines"

/-- Apply the per-replica plan while the refresh lock excludes foreign replacements. -/
private def absorbForeign (d : Dirs) (held : RefreshLock d) (ownReplica : Option String)
    (localSegs final : List SegmentData) : TlM (List String × Bool) := do
  let plans := planSegments ownReplica localSegs final
  let mut absorbed := []
  for p in plans do
    match p.action with
    | .recover =>
      if ← recoverOwnSegment d p.replicaId p.incoming then absorbed := p.replicaId :: absorbed
    | .replace =>
      writeForeignSegment d held p.replicaId p.incoming
      absorbed := p.replicaId :: absorbed
    | .keep => pure ()
  return (absorbed.reverse, mayMarkRefresh plans)

/-- Record the reconciled tip in the read-time refresh marker, best-effort: a
    marker-write failure must never fail an otherwise-successful sync (the next
    read just re-materializes). Keeps a read right after `tl sync` on the fast
    path instead of re-reading the ref it already reconciled. -/
private def markTip (d : Dirs) (held : RefreshLock d) : Option String → TlM Unit
  | some t => try storeRefMark d held t catch _ => pure ()
  | none => pure ()

/-- The own segment's bytes within `localSegs` (empty if this replica has not
    written yet, or the own replica id is unknown). -/
private def ownBytesOf (ownReplica : Option String) (localSegs : List SegmentData) : ByteArray :=
  match ownReplica with
  | some own => replicaBytes localSegs own
  | none => ByteArray.empty

/-- Record the publish marker after a reconcile that left our own segment in
    `tip` (best-effort, and only with a known own replica + an existing ref — a
    marker against `none` would never match a future `refTip`). -/
private def markPub (d : Dirs) (held : RefreshLock d) (ownReplica : Option String) (localSegs : List SegmentData) :
    Option String → TlM Unit
  | some t =>
    match ownReplica with
    | some _ => try storeSyncPub d held t (ownBytesOf ownReplica localSegs) catch _ => pure ()
    | none => pure ()
  | none => pure ()

/-- The bounded CAS-retry: a sibling that moves the ref between our read and
    our `update-ref` costs one re-read, never a clobber. Same-machine worktree
    contention is brief, so the cap only guards a pathological live-lock. -/
private def maxAttempts : Nat := 8

/-- `beforeCas` runs immediately before each publish's compare-and-set; it is
    a parameter only so a test can deterministically *lose* the CAS (moving
    the ref like a racing sibling between the read and the `update-ref`) and
    pin the retry's re-read. Production callers omit it. -/
private def reconcile (d : Dirs) (held : RefreshLock d) (ownReplica : Option String)
    (localSegs : List SegmentData) (beforeCas : TlM Unit) (usePublishMarker : Bool) : Nat → TlM LocalOutcome
  | 0 => throw (.mk' .internal
      "sync: refs/tl/log kept moving under concurrent writers — retry `tl sync`")
  | fuel + 1 => do
    let pinned ← pinLogRef d
    let tip := pinned.map (·.oid)
    -- Auto-publication can skip an unchanged own segment. Explicit sync also
    -- repairs materialized foreign files, whose bytes this marker does not cover.
    let ownBytes := ownBytesOf ownReplica localSegs
    if usePublishMarker && ownReplica.isSome then
      if let some (mTip, mLen, mHash) ← loadSyncPub d then
        if tip == some mTip && ownBytes.size == mLen && ByteArray.hash ownBytes == mHash then
          return { ran := true, published := false, absorbed := [], tip }
    let (refSegs, refForeign) ← readPinnedEntries? d pinned
    let merged := unionSegments refSegs localSegs
    -- publish only our own ops, and only when they change the ref (a worktree
    -- with no own writes never re-sorts a sibling's segment into a churn
    -- commit; a carried-unknown entry rides every commit built but never
    -- prompts one — ADR-0008 transport preserve-unknown)
    let publish := ownReplica.isSome && !segsEquiv merged refSegs
    if publish then
      beforeCas
      match ← writeRefCas d merged refForeign tip with
      | none => reconcile d held ownReplica localSegs beforeCas usePublishMarker fuel  -- lost the CAS race: retry
      | some newTip =>
        let (absorbed, complete) ← absorbForeign d held ownReplica localSegs merged
        if complete then markTip d held (some newTip)
        markPub d held ownReplica localSegs (some newTip)
        return { ran := true, published := true, absorbed, incomplete := !complete, tip := some newTip }
    else
      -- `merged`'s foreign content equals the ref's (the local cache is a
      -- subset of the canonicalized ref), so we can absorb without writing it
      let (absorbed, complete) ← absorbForeign d held ownReplica localSegs merged
      if complete then markTip d held tip
      -- own's content is in `tip` (no divergence ⇒ no publish), so record the
      -- marker for the next fast-out (no-op when `tip` is none — no ref yet)
      markPub d held ownReplica localSegs tip
      return { ran := true, published := false, absorbed, incomplete := !complete, tip }

/-- The local leg: reconcile against `refs/tl/log` (publish own, absorb
    siblings). A no-op `ran := false` outside a git repo — there is no shared
    ref to reconcile against, and the remote leg reports `no-upstream`.
    `beforeCas` is the test-only CAS-race seam (see `reconcile`); production
    callers omit it. -/
def syncLocal (d : Dirs) (ownReplica : Option String)
    (beforeCas : TlM Unit := pure ()) (usePublishMarker : Bool := false) : TlM LocalOutcome := do
  if !(← inGitRepo d) then
    return { ran := false, published := false, absorbed := [], tip := none }
  liftSys (mapSysError d.relLocal) (Sys.mkdirNoFollow d.base d.relLocal)
  withStoreLock d .refresh fun held => do
    let (localSegs, _) ← readSegments d
    reconcile d held ownReplica localSegs beforeCas usePublishMarker maxAttempts


/-! ## Read-time refresh (ADR-0016 §3) -/

/-- What a read-time refresh did, for the read echo and the tests. -/
structure RefreshOutcome where
  /-- Did the ref move since last time, prompting a materialize? -/
  refreshed : Bool
  /-- Replica ids changed by foreign writeback or own append recovery. -/
  absorbed : List String
  /-- The ref OID now reflected in `.tl/log/` (`none` when there is no ref). -/
  tip : Option String
  /-- Set when the refresh could not run (no git, read-only FS, a racing
      refresher): the read still succeeds — a moment stale — and this carries
      the reason for callers that want to surface it. -/
  degraded : Option String
deriving Repr, Inhabited

private def refreshLocked (d : Dirs) (held : RefreshLock d) (ownReplica : Option String) (beforeMark : TlM Unit) :
    TlM RefreshOutcome := do
  match ← pinLogRef d with
  | none => return { refreshed := false, absorbed := [], tip := none, degraded := none }
  | some pinned =>
    let tip := pinned.oid
    if (← loadRefMark d) == some tip then
      return { refreshed := false, absorbed := [], tip := some tip, degraded := none }
    -- A previously owned segment may now be foreign after a re-mint.
    -- Materialize the union so its unpublished complete lines survive.
    let (refSegs, _) ← readPinnedEntries d pinned
    let (localSegs, _) ← readSegments d
    let (absorbed, complete) ← absorbForeign d held ownReplica localSegs (unionSegments refSegs localSegs)
    unless complete do
      return { refreshed := false, absorbed, tip := some tip, degraded := some incompleteRefreshMessage }
    beforeMark
    storeRefMark d held tip
    return { refreshed := true, absorbed, tip := some tip, degraded := none }

private def refreshBody (d : Dirs) (ownReplica : Option String) (beforeMark : TlM Unit) :
    TlM RefreshOutcome := do
  let pinned ← try pinLogRef d catch e => do
    if ← inGitRepo d then throw e else pure none
  let tip := pinned.map (·.oid)
  if tip.isNone || (← loadRefMark d) == tip then
    return { refreshed := false, absorbed := [], tip, degraded := none }
  -- A busy reader can fall back to its current disk view. The winner owns
  -- materialization through marker publication. Re-pin after taking the lock.
  withStoreLock d .refresh (timeoutMs := 0) fun held => refreshLocked d held ownReplica beforeMark


/-- Read-time refresh: before a read folds `.tl/log/`, cheaply detect whether a
    sibling published to the shared `refs/tl/log` (an O(1) OID compare against
    the `ref-mark`) and, only if it moved, materialize the changed foreign
    segments into `.tl/log/` (atomic foreign replace or locked own append),
    preserving complete lines already on disk. A worktree sees its siblings
    without an explicit `tl sync`,
    while git stays off the steady-state read path (an unchanged ref costs one
    `rev-parse` + one small file read).

    Best-effort, with a worktree lock when materialization is needed: any failure — git absent, a read-only
    filesystem, a concurrent refresher — degrades to "fold what is on disk"
    and never fails the read (ADR-0016 §3). It catches both thrown `Tl.Error`s
    and raw `IO.Error`s for that reason. A genuine path-safety / corruption
    problem is not hidden: the subsequent `readState` fold re-encounters and
    surfaces it through the normal read policy. -/
def refreshFromRef (d : Dirs) (ownReplica : Option String)
    (beforeMark : TlM Unit := pure ()) : TlM RefreshOutcome := do
  -- stealth (ADR-0001 §7): a single local replica that is never shared — so it
  -- neither publishes nor absorbs. Skip the ref entirely (no `rev-parse`, no
  -- foreign-segment writeback): a clean no-op, not a degraded read.
  if ← isStealth d then
    return { refreshed := false, absorbed := [], tip := none, degraded := none }
  match ← ((refreshBody d ownReplica beforeMark).run.toBaseIO : IO _) with
  | .ok (.ok o) => return o
  | .ok (.error e) =>
    return { refreshed := false, absorbed := [], tip := none, degraded := some e.message }
  | .error ioErr =>
    return { refreshed := false, absorbed := [], tip := none, degraded := some (toString ioErr) }

end Tl.Sync
