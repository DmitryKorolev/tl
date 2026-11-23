/-
`Tl.Store.Lock` — the mutation lock and the locked critical section
(ADR-0015 §1).

`transact` is the one write path: *acquire → load replica (auto-mint if
absent) → materialize → read+advance the HLC (the absent arm reseeds from
`max(max line-scoped HLC over every local segment, now())` — ADR-0007; the
whole branch runs inside the lock, never before acquisition) → build the
records (guards may refuse before anything is written) → append → fsync →
persist clock → release*. Acquisition is a bounded non-blocking poll: a
contended lock fails `lock-busy` after the timeout rather than blocking
forever; no stale-lock reclaim is needed (the OS releases an exiting
holder's flock).
-/
import Tl.Store.Local
import Tl.Store.Materialize
import Tl.Store.Cache

namespace Tl.Store

open Tl.Crdt (Stamp)
open Tl.Clock (Hlc)
open Tl.Format

/-- A quarantine is segment metadata. It can be recorded by an operator
    holding a foreign copy as well as the owner. Use refresh → mutation lock
    order to exclude both foreign replacement and an ordinary own append.
    The line number is only a locator; its digest must still match under lock. -/
def quarantineLine (d : Dirs) (rid : String) (line : Nat) (expected actor : String) :
    TlM (Tl.Clock.Replica × Bool) := do
  unless (Tl.Clock.Replica.mk rid).valid && line > 0 && expected.length == 64 &&
      expected.toList.all Char.isHexDigit do
    throw (.mk' .usage "use the canonical replica ID, positive line number and SHA-256 from the current refusal")
  withStoreLock d .refresh fun _ => do
    withStoreLock d .mutation fun held => do
      let previous ← readSegment d rid
      let lines := completeLines previous
      let some raw := lines[line - 1]?
        | throw (.mk' .notFound "the selected line is absent — rerun tl doctor for its current location")
      unless Tl.Hash.Sha256.toHex (Tl.Hash.Sha256.digest raw) == expected.toLower do
        throw (.mk' .staleLine "the selected line has changed — rerun tl doctor and inspect the current bytes")
      let .error error := decodeOwnedLine rid raw
        | throw {
            code := .notQuarantinable
            message := "the selected line is a valid operation — use the ordinary task commands to change its state"
            context := [("reason", .str "valid-operation")] }
      if (quarantineTarget? rid raw).isSome then
        throw {
          code := .notQuarantinable
          message := "this line is a quarantine decision — select the damaged line reported by tl doctor"
          context := [("reason", .str "quarantine-marker")] }
      unless repairableDamage raw error do
        throw (.mk' .unknownVersion "this record declares a newer log version — upgrade tl to interpret it")
      let replica ← loadOrMintReplica d held
      if (quarantineIndex rid lines).contains raw.data then return (replica, false)
      let marker := (quarantineRecord rid raw (some actor)).render.toUTF8
      appendSegmentRawLocked d held rid [marker] previous
      return (replica, true)


/-- What a write sees under the lock: the materialized state (for guards),
    the located dirs, this working copy's replica, and the injected `now`. -/
structure TxContext where
  dirs : Dirs
  replica : Tl.Clock.Replica
  loaded : Loaded
  now : Nat

private def unpackHlc (packed : Nat) : Hlc := ⟨packed / 2 ^ 16, packed % 2 ^ 16⟩

/-- Mint `n` fresh stamps: each advances the clock (`localEvent`, saturation
    → `corrupt-clock reason:"saturated"`) and draws a 128-bit nonce from the
    OS CSPRNG. -/
def mintStamps (replicaVal : Nat) (clock0 : Hlc) (now : Nat) (n : Nat) :
    TlM (List Stamp × Hlc) := do
  let mut clock := clock0
  let mut stamps : List Stamp := []
  for _ in [0:n] do
    clock ← match Hlc.localEvent clock now with
      | .ok h => pure h
      | .error msg => throw (saturatedClock msg)
    let bytes ← liftSys (fun e => .mk' .internal s!"entropy unavailable: {e}")
      (Sys.entropy 16)
    unless bytes.size == 16 do
      throw (.mk' .internal
        "the entropy source returned a short read — this is a bug in tl; please report it")
    stamps := ⟨clock.pack, replicaVal, Sys.natOfBytesBE bytes⟩ :: stamps
  -- built in reverse (cons, not the O(n²) right-append); restore mint order so
  -- stamp i pairs with wireOp i and the HLCs stay ascending (`transact`)
  return (stamps.reverse, clock)

/-- Pair planned operations with stamps in mint order, refusing a short budget. -/
def assembleRecords (actor : Option String) (ops : List WireOp) (stamps : List Stamp) :
    Except Tl.Error (List ParsedOp) :=
  if ops.length > stamps.length then
    .error (.mk' .internal s!"transact built {ops.length} records for {stamps.length} stamps")
  else
    .ok (List.zipWith (fun op stamp =>
      ({ v := op.recordVersion, op, stamp, actor } : ParsedOp)) ops stamps)

/-- Successful assembly records every operation in order and consumes exactly
    the corresponding prefix of the minted stamps. -/
theorem assembleRecords_order (actor : Option String) (ops : List WireOp)
    (stamps : List Stamp) (records : List ParsedOp)
    (h : assembleRecords actor ops stamps = .ok records) :
    records.map ParsedOp.op = ops ∧ records.map ParsedOp.stamp = stamps.take ops.length := by
  unfold assembleRecords at h
  split at h
  · contradiction
  · rename_i enough
    cases h
    have fits : ops.length ≤ stamps.length := Nat.le_of_not_gt enough
    clear enough
    induction ops generalizing stamps with
    | nil => exact ⟨rfl, rfl⟩
    | cons op ops ih =>
      cases stamps with
      | nil => exact (Nat.not_succ_le_zero _ fits).elim
      | cons stamp stamps =>
        obtain ⟨hOps, hStamps⟩ := ih stamps (Nat.le_of_succ_le_succ fits)
        exact ⟨congrArg (op :: ·) hOps, congrArg (stamp :: ·) hStamps⟩

private def transactLocked {α : Type} (d : Dirs) (actor : Option String)
    (prepare : TxContext → Except Tl.Error
      (Nat × (List Stamp → Except Tl.Error (List WireOp × α))))
    (timeoutMs : Nat) (syncMechanism : Sys.SyncMechanism) :
    TlM (TxContext × List ParsedOp × α) := do
  withStoreLock d .mutation (timeoutMs := timeoutMs) fun held => do
    let replica ← loadOrMintReplica d held
    let (segs, segNotes) ← readSegments d
    let now ← liftSys (fun e => .mk' .internal s!"clock read failed: {e}") nowMs
    -- skew-check foreign segments against `now` (ADR-0007): a future-dated
    -- foreign op neither folds into the guard state nor inflates the reseed.
    -- The guard state folds through the cache (ADR-0022) — under the lock, so
    -- the write path stops paying the whole-log refold; the appended ops are
    -- not folded into the persisted cache here (it is keyed to the pre-append
    -- bytes and stays exactly valid — the next invocation folds the suffix).
    let cache ← loadCache d
    let (loaded0, refreshed) := materializeCached segs cache false (some now) (some replica.id)
    if let some c := refreshed then
      saveCache d c
    let loaded := { loaded0 with warnings := segNotes ++ loaded0.warnings }
    -- a refused own segment fails the write: guards would run against a
    -- wrong fold, and the segment needs repair anyway (ADR-0008 §corruption)
    if let some r := loaded.refused.find? (·.replicaId == replica.id) then
      throw r.error
    -- the max HLC the own segment already carries — the floor the present clock must
    -- clear so this replica's new writes beat its earlier ones even if the persisted
    -- clock is stale (a crash in the §1 window, or a stray `init` zeroing it). It is
    -- deliberately not floored past within-window foreign HLCs: a folded foreign op
    -- with a higher HLC may win LWW — pure last-writer-wins, eventual consistency;
    -- there is no causal-safety-across-transport (that is why no `observeRemote` rule
    -- exists). The absent arm below floors by the all-segment max only because it has
    -- no persisted clock to trust. `materializeCached` already decoded the own
    -- segment, so its max is threaded out as `loaded.ownMaxHlc` — no re-decode.
    let ownMax : Nat := loaded.ownMaxHlc
    let clock0 ← match ← loadClock d with
      -- present clock: floor by the own-segment max (crash/`init`-zero recovery);
      -- localEvent then advances past `now`.
      | some h => pure (unpackHlc (max h.pack ownMax))
      | none =>
        -- the pinned absent-clock reseed (ADR-0007): max over all segments'
        -- within-window writes (covers the byte-copied orphan under the old
        -- replica id) and now, inside the lock. `loaded.maxHlc` already excludes
        -- skew-deferred foreign HLCs, so a *future-dated* orphan (a wrong-clock
        -- copy, > now+W) does not drag the reseed forward: it stays ~now rather
        -- than honoring a future timestamp. The freshly-minted replica id starts
        -- its own monotonic sequence regardless, so this only loses LWW to the
        -- orphan until wall-clock catches up (eventual), never propagating the
        -- inflation onward (ADR-0007 skew window).
        pure (unpackHlc (max loaded.maxHlc (now * 2 ^ 16)))
    let ctx : TxContext := { dirs := d, replica, loaded, now }
    let some replicaVal := replica.toNat?
      | throw (.mk' .internal
          "replica id failed to decode after validation — this is a bug in tl; please report it")
    let (nStamps, build) ← MonadExcept.ofExcept (prepare ctx)
    let (stamps, clockN) ← mintStamps replicaVal clock0 now nStamps
    let (wireOps, decision) ← MonadExcept.ofExcept (build stamps)
    let parsed ← MonadExcept.ofExcept (assembleRecords actor wireOps stamps)
    unless parsed.isEmpty do
      let ownBytes := ((segs.find? (·.replicaId == replica.id)).map (·.bytes)).getD ByteArray.empty
      appendOwn d held replica.id (parsed.map renderLine) ownBytes syncMechanism
      persistClock d held clockN syncMechanism
    return (ctx, parsed, decision)

/-- For writes that need stamps to build their operations. The build may
    use fewer stamps than its fixed budget and may refuse before appending. -/
def transactDeciding {α : Type} (d : Dirs) (actor : Option String) (nStamps : Nat)
    (build : TxContext → List Stamp → Except Tl.Error (List WireOp × α))
    (timeoutMs : Nat := defaultLockTimeoutMs)
    (syncMechanism : Sys.SyncMechanism := Sys.sync) :
    TlM (TxContext × List ParsedOp × α) :=
  transactLocked d actor (fun ctx => .ok (nStamps, build ctx)) timeoutMs syncMechanism

/-- For writes whose operations can be decided before stamping. Plan once
    under the mutation lock and mint exactly one stamp per planned operation. -/
def transactPlanned {α : Type} (d : Dirs) (actor : Option String)
    (plan : TxContext → Except Tl.Error (List WireOp × α))
    (timeoutMs : Nat := defaultLockTimeoutMs)
    (syncMechanism : Sys.SyncMechanism := Sys.sync) :
    TlM (TxContext × List ParsedOp × α) :=
  transactLocked d actor (fun ctx => do
    let (ops, decision) ← plan ctx
    return (ops.length, fun _ => .ok (ops, decision))) timeoutMs syncMechanism

/-- For callers that only need the appended records. Both forms share the lock,
    stamp budget, and durability sequence. -/
def transact (d : Dirs) (actor : Option String) (nStamps : Nat)
    (build : TxContext → List Stamp → Except Tl.Error (List WireOp))
    (timeoutMs : Nat := defaultLockTimeoutMs)
    (syncMechanism : Sys.SyncMechanism := Sys.sync) : TlM (TxContext × List ParsedOp) := do
  let (ctx, parsed, ()) ← transactDeciding d actor nStamps
    (fun ctx stamps => (build ctx stamps).map (·, ())) timeoutMs syncMechanism
  return (ctx, parsed)

end Tl.Store
