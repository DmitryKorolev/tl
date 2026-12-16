/-
`Tests.PerfTests` — scaling assertions over synthetic logs (the standing
algorithmic-efficiency principle, CLAUDE.md Code rules, enforced in CI).

Most workhorses run at two op scales (100 and 400, ×4) with a ratio
assertion: growth must stay far below quadratic (×16) — a generous ×12 with
a small-scale floor, so a regression to an accidental quadratic fails loudly
while honest machine noise on a near-linear path does not (the
timing-flake-proof intent; per-call counters would need kernel hooks the
proofs do not carry).

Covered: the cold fold (`foldFast`, a full refold with no cache), the warm
cached materialize (the suffix-fold read path), the batched rollup
(`effStatusAllH`) over shallow and deep graphs with shared descendants, the fast queue (`readyFast`), the fast diagnostics
(`cyclesFast`/`precCyclesFast`), the provenance map, and the sync line-union.
The cold fold is now near-linear — batched canonical construction (mergeSort +
adjacent collapse, O(N log N), `foldFast_eq_fold`) replaced the per-op
positional insert (the old Θ(ops×issues)) — so it is asserted by the ×4-ops
ratio like the other fast paths.

The diagnostics run the certificate path (Tarjan + proved checker,
`SccFast.lean`/`CyclesFast.lean`) and get ratio rows measured twice: on the
healthy acyclic fixture (cyclic set empty — the dogfooding profile) and on
a blocks-ring over every id (one giant SCC — the shape the old per-node
closure was Θ(V·(V+E)) on). Both bench the SCC machinery over state views
hoisted once, with reps sized so the small-scale total clears ratioRow's
30ms floor on a typical dev machine — below the floor the row silently
degrades to its absolute backstop, so if hardware speeds shift, re-tune the
reps until the small time again exceeds 30ms. The fast branch being taken
at these very scales is asserted by its own row (a scale-dependent
certificate rejection would otherwise read as a quiet slowdown). The full
diagnostics command path additionally pays the
OR-Set view scans (`presentElements`, one pass over the entry list —
near-linear on tombstone-light logs) and the accepted SCC witness-grouping
residual (Θ(cyclic-nodes × cycle-components), zero on healthy graphs);
that total is pinned by an explicit absolute ceiling row, not a ratio. If the certificate were ever rejected, the
fallback's quadratic cost would blow the machinery ratios — and the
fast-branch-taken tests in `CrossTests` catch it sooner and by name.
-/
import Tl.Store.Cache
import Tl.Kernel.ReadyFast
import Tl.Kernel.CyclesFast
import Tl.Kernel.Path
import Tl.Cli.Project
import Tl.Sync.Merge
import Tl.Hash.Sha256
import Tests.Harness

namespace Tl.Tests

open Tl.Store
open Tl.Format
open Tl.Kernel
open Tl.Cli (provenanceMap)
open Tl.Sync (unionLines)

private def stem : String := "0123456789abc"

private def synthNow : Nat := 2000000000000

/-- A synthetic id pool of `n` distinct 16-char Crockford ids. -/
private def synthId (k : Nat) : String :=
  toCrockford (10 ^ 18 + k) 16

/-- `n` ops: a create per id, a parent edge per non-root (chains of 8 with
    occasional extra parents — diamonds), a blocks edge per pair neighbor,
    and a close per eighth id — enough graph structure that every measured
    path does real work. -/
private def synthOps (n : Nat) (base : Nat := synthNow) : List ParsedOp :=
  let replicaVal := (ofCrockford? stem).getD 0
  let mk (idx : Nat) (op : WireOp) : ParsedOp :=
    { v := op.recordVersion, op
      stamp := ⟨(base - 100000 + idx) * 2 ^ 16, replicaVal, 10 ^ 9 + idx⟩
      actor := some "perf" }
  (List.range n).flatMap (fun k =>
    let id := synthId k
    let creat := mk (4 * k) (.create id { title := some s!"t{k}" })
    let parents :=
      if k % 8 == 0 then []
      else [mk (4 * k + 1) (.depAdd (synthId (k - 1), id, EdgeKind.Parent))]
        ++ (if k % 5 == 0 then
              [mk (4 * k + 2) (.depAdd (synthId (k / 2), id, EdgeKind.Parent))]
            else [])
    let blocks :=
      if k % 3 == 0 && k > 0 then
        [mk (4 * k + 3) (.depAdd (id, synthId (k - 1), EdgeKind.Blocks))]
      else []
    -- the open working set stays bounded (~32, the dogfooding profile): the
    -- epic's regressions were ops-growth at a small working set, and `ready`
    -- is inherently per-open-candidate work — an unbounded open set would
    -- measure the workload's size, not a regression
    let closes :=
      if k ≥ 32 then [mk (4 * n + k) (.close id .Done)] else []
    creat :: parents ++ blocks ++ closes)

/-- Two nodes per layer, with both children shared by both parents at the
    preceding layer. The graph grows linearly with depth while the number
    of paths doubles. All leaves are closed, so rollup follows the full graph. -/
private def rollupDiamondOps (depth : Nat) : List ParsedOp :=
  let replica := (ofCrockford? stem).getD 0
  let mk (idx : Nat) (op : WireOp) : ParsedOp :=
    { v := op.recordVersion, op
      stamp := ⟨(synthNow - 100000 + idx) * 2 ^ 16, replica, 10 ^ 9 + idx⟩
      actor := some "perf" }
  let count := 2 * depth + 1
  let creates := (List.range count).map fun k =>
    mk k (.create (synthId k) { title := some s!"d{k}" })
  let edges := (List.range (2 * depth)).flatMap fun k =>
    let layer := k / 2
    let child := synthId (k + 1)
    if layer == 0 then
      [mk (count + 2 * k) (.depAdd (synthId 0, child, .Parent))]
    else
      [mk (count + 2 * k) (.depAdd (synthId (2 * layer - 1), child, .Parent)),
       mk (count + 2 * k + 1) (.depAdd (synthId (2 * layer), child, .Parent))]
  creates ++ edges ++ [
    mk (3 * count) (.close (synthId (count - 2)) .Done),
    mk (3 * count + 1) (.close (synthId (count - 1)) .Done)]

/-- A blocks-ring over every id — one giant SCC, all issues open: the
    dense-cycle stress for the diagnostics. -/
private def ringOps (n : Nat) : List ParsedOp :=
  let replicaVal := (ofCrockford? stem).getD 0
  let mk (idx : Nat) (op : WireOp) : ParsedOp :=
    { v := op.recordVersion, op
      stamp := ⟨(synthNow - 100000 + idx) * 2 ^ 16, replicaVal, 10 ^ 9 + idx⟩
      actor := some "perf" }
  (List.range n).flatMap (fun k =>
    [mk (2 * k) (.create (synthId k) { title := some s!"r{k}" }),
     mk (2 * k + 1) (.depAdd (synthId k, synthId ((k + 1) % n), EdgeKind.Blocks))])

/-- A wide blocks graph for the dep-path witness extractor (`blocksPath`): a source
    `a` (id 0) fans into a width-`n` middle layer X (ids `1..n`), and each `x_i`
    blocks two distinct next-layer nodes `y_i` and `y_{i+1 mod n}` (ids `n+1..2n`),
    so one round's frontier (all of X) expands to a list of `2n` successors with `n`
    distinct targets and duplicate in-edges. This is the shape the retired engine was
    Θ(n²) on — the round's list `dedup` over `n` distinct successors, and the
    per-discovered-node `parentOf` rescan of the `n`-wide frontier — while `V+E` is
    Θ(n). The target `b` is `y_{n-1}` (id `2n`). -/
private def wideOps (n : Nat) : List ParsedOp :=
  let replicaVal := (ofCrockford? stem).getD 0
  let mk (idx : Nat) (op : WireOp) : ParsedOp :=
    { v := op.recordVersion, op
      stamp := ⟨(synthNow - 100000 + idx) * 2 ^ 16, replicaVal, 10 ^ 9 + idx⟩
      actor := some "perf" }
  let creates := (List.range (2 * n + 1)).map (fun k =>
    mk k (.create (synthId k) { title := some s!"w{k}" }))
  let aToX := (List.range n).map (fun i =>
    mk (2 * n + 1 + i) (.depAdd (synthId 0, synthId (i + 1), EdgeKind.Blocks)))
  let xToY := (List.range n).flatMap (fun i =>
    [mk (3 * n + 1 + 2 * i) (.depAdd (synthId (i + 1), synthId (n + 1 + i), EdgeKind.Blocks)),
     mk (3 * n + 2 + 2 * i)
       (.depAdd (synthId (i + 1), synthId (n + 1 + ((i + 1) % n)), EdgeKind.Blocks))])
  creates ++ aToX ++ xToY

/-- A tombstone-heavy edge set: `n` blocks edges `0→k` added, then the first
    `n/2` removed (each observing its own add-tag). So the edge OR-Set holds `n`
    add entries and `n/2` tombstone entries, and `presentEdges` (=
    `presentElements`) walks the two. The retired form probed `removedOf` (an
    `AMap.find`) per add entry → Θ(#adds × #removed), quadratic; the merge-join
    is O(#adds + #removed). No other fixture has removals, so this is the only
    row that pins the load-bearing OR-Set fix. -/
private def tombstoneOps (n : Nat) : List ParsedOp :=
  let replicaVal := (ofCrockford? stem).getD 0
  let stampAt (idx : Nat) : Tl.Crdt.Stamp := ⟨(synthNow - 100000 + idx) * 2 ^ 16, replicaVal, 10 ^ 9 + idx⟩
  let mk (idx : Nat) (op : WireOp) : ParsedOp :=
    { v := op.recordVersion, op, stamp := stampAt idx, actor := some "perf" }
  let creates := (List.range (n + 1)).map (fun k => mk k (.create (synthId k) { title := some s!"e{k}" }))
  let addIdx (k : Nat) : Nat := (n + 1) + k
  let adds := (List.range n).map (fun j =>
    mk (addIdx (j + 1)) (.depAdd (synthId 0, synthId (j + 1), EdgeKind.Blocks)))
  let removes := (List.range (n / 2)).map (fun j =>
    mk (addIdx (j + 1) + n)
      (.depRemove (synthId 0, synthId (j + 1), EdgeKind.Blocks)
        (Tl.Crdt.FinSet.singleton (stampAt (addIdx (j + 1))))))
  creates ++ adds ++ removes

/-- A *within-element* tombstone-heavy edge: ONE blocks edge re-added `n` times
    (distinct stamps ⇒ `n` add-tags at one key) and removed `n` times (each
    observing one distinct tag ⇒ `n` tombstones at that key). So the edge OR-Set
    holds a single entry whose tag set and tombstone set are both size `n`, and
    `entryLive` on it tests each tag against the tombstone set. The retired
    per-tag `∉` FinSet scan is Θ(#tags × #tombstones) = Θ(n²); the within-element
    merge-join (`anyNotIn`) is O(n). `tombstoneOps` (n edges, one tag each) pins
    only the cross-element merge-join; this pins the within-element one. -/
private def repeatReAddOps (n : Nat) : List ParsedOp :=
  let replicaVal := (ofCrockford? stem).getD 0
  let stampAt (idx : Nat) : Tl.Crdt.Stamp := ⟨(synthNow - 100000 + idx) * 2 ^ 16, replicaVal, 10 ^ 9 + idx⟩
  let mk (idx : Nat) (op : WireOp) : ParsedOp :=
    { v := op.recordVersion, op, stamp := stampAt idx, actor := some "perf" }
  let e : IssueId × IssueId × EdgeKind := (synthId 0, synthId 1, EdgeKind.Blocks)
  let creates := [mk 0 (.create (synthId 0) { title := some "e0" }),
                  mk 1 (.create (synthId 1) { title := some "e1" })]
  let adds := (List.range n).map (fun j => mk (2 + j) (.depAdd e))
  let removes := (List.range n).map (fun j =>
    mk (2 + n + j) (.depRemove e (Tl.Crdt.FinSet.singleton (stampAt (2 + j)))))
  creates ++ adds ++ removes

private def segsOf (ops : List ParsedOp) : List SegmentData :=
  [{ replicaId := stem
     bytes := (ops.foldl (fun a p => a ++ renderLine p ++ "\n") "").toUTF8 }]

private def timeMs (act : IO α) : IO (α × Nat) := do
  let t0 ← IO.monoMsNow
  let r ← act
  let t1 ← IO.monoMsNow
  return (r, t1 - t0)

/-- Run `act` `reps` times, observing its Nat result so the work cannot be
    elided; returns total ms. -/
private def bench (reps : Nat) (act : Unit → Nat) : IO Nat := do
  let (acc, ms) ← timeMs (do
    let mut acc := 0
    for _ in [0:reps] do
      acc := acc + act ()
    return acc)
  -- consume acc through IO so the loop cannot be dropped
  if acc == 0xffffffff then IO.println "" else pure ()
  return ms

/-- One scaling row: the ×4-op growth must stay under ×12 (quadratic is ×16)
    with a 30ms floor against timer noise, plus a generous absolute ceiling. -/
private def ratioRow (name : String) (tSmall tBig : Nat) : Outcome :=
  let floor := max tSmall 30
  check s!"{name}: ×4 ops grows ≤ ×12 (small {tSmall}ms, big {tBig}ms)"
    (tBig ≤ 12 * floor && tBig ≤ 8000)
    s!"small={tSmall}ms big={tBig}ms"

private def rollupDiamondTiming (depth reps : Nat) : IO (Nat × Bool) := do
  let (loaded, _) := materializeCached (segsOf (rollupDiamondOps depth))
    none false (some synthNow) (some stem)
  let stateRef ← IO.mkRef loaded.state
  let root := synthId 0
  let (checksum, elapsed) ← timeMs do
    let mut checksum := 0
    for _ in [0:reps] do
      -- Read through IO so the compiled loop runs a fresh rollup each time.
      let state ← stateRef.get
      let memo := state.effStatusAllH
      if memo[root]? == some Status.Done then
        checksum := checksum + memo.size
    return checksum
  return (elapsed, checksum == reps * (2 * depth + 1))

private def rollupDiamondPerf : IO Outcome := do
  let initialReps := 1200
  let sample ← rollupDiamondTiming 4 initialReps
  let sampleMs := max sample.1 1
  let scale := (60 + sampleMs - 1) / sampleMs
  let reps := initialReps * scale
  let (shallow, shallowComplete) ←
    if scale == 1 then pure sample else rollupDiamondTiming 4 reps
  let (deep, deepComplete) ← rollupDiamondTiming 12 reps
  return check
    s!"batched rollup (shared descendants): depth 4 to 12 grows ≤ ×12 (small {shallow}ms, big {deep}ms)"
    (shallowComplete && deepComplete && shallow ≥ 30 && deep ≤ 12 * shallow && deep ≤ 8000)
    s!"complete: {shallowComplete}/{deepComplete}, small={shallow}ms big={deep}ms, reps={reps}"

def perfTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let scales := [(100, 4), (400, 4)]
  let mut results : List (Nat × List (String × Nat)) := []
  let mut fulls : List (Nat × Nat) := []
  let mut certScaleOk := true
  for (n, reps) in scales do
    let ops := synthOps n
    let segs := segsOf ops
    -- setup: one cold fold per scale to seed the cache for the warm/rollup rows
    let (loaded, cache?) := materializeCached segs none false (some synthNow) (some stem)
    let cache := cache?.getD ⟨[], State.empty⟩
    let s := loaded.state
    let rollup := s.effStatusAll
    -- the cold fold (no cache ⇒ a full refold through `foldFast`): now batched
    -- canonical construction (mergeSort + collapse, O(N log N)), so it is
    -- asserted near-linear like the other fast paths — the per-op positional
    -- insert (the old Θ(ops×issues)) is gone (foldFast_eq_fold)
    let cold ← bench reps (fun _ =>
      (materializeCached segs none false (some synthNow) (some stem)).1.ops.length)
    let warm ← bench (2 * reps) (fun _ =>
      (materializeCached segs (some cache) false (some synthNow) (some stem)).1.ops.length)
    -- `ready` is near-linear (×4 ops ⇒ ~×4.4): the dominant cost was `parentEdges`
    -- doing an O(N) `hasIssue` scan per Parent edge (Θ(E·N)); `readyFast` now reads
    -- it through `parentEdgesFast` (presence via a once-built hash set, O(E),
    -- `parentEdgesFast_eq`). R (ready candidates) is bounded, so the per-candidate
    -- `weightFast` cone is not the driver. De-floor-masked: benched well above the
    -- 30ms floor so the ×12 ratio actually bites (previously masked at reps=1).
    let rdy ← bench 2500 (fun _ => (State.readyFast rollup s synthNow).length)
    -- the diagnostics machinery (the certificate SCC path) over state views
    -- hoisted once: adjacency bucketing, presence/rollup hash views, Tarjan,
    -- the checker, and witness reconstruction — the cycleCount shape (three
    -- graphs). The full command path additionally pays the OR-Set view
    -- scans (presentIssues/presentEdges/parentEdges — near-linear on
    -- tombstone-light logs) — the ceiling row below pins that total.
    let present := s.presentIssues
    let edges := s.presentEdges
    let pe := s.parentEdges
    let cyc ← bench 100 (fun _ =>
      (State.cyclesFastWith present edges EdgeKind.Blocks).length
      + (State.cyclesFastWith present edges EdgeKind.Parent).length
      + (State.precCyclesFastWith rollup present edges pe s).length)
    -- the fast cert branch must actually be taken at these scales, not only on
    -- the ≤8-node cross-test graphs — a scale-dependent rejection (fuel, depth)
    -- would otherwise surface as nothing but a quiet slowdown. Reads the
    -- production cert-acceptance guard over the same successor wiring.
    certScaleOk := certScaleOk
      && State.cyclesCertAcceptedWith present edges EdgeKind.Blocks
      && State.cyclesCertAcceptedWith present edges EdgeKind.Parent
      && State.precCyclesCertAcceptedWith rollup present edges pe s
    let fullCyc ← bench 1 (fun _ =>
      (State.cyclesFast s EdgeKind.Blocks).length
      + (State.cyclesFast s EdgeKind.Parent).length
      + (State.precCyclesFast rollup s).length)
    fulls := fulls ++ [(n, fullCyc)]
    -- the dense-cycle stress: one giant SCC over all ids
    let rsegs := segsOf (ringOps n)
    let (rloaded, _) := materializeCached rsegs none false (some synthNow) (some stem)
    let rs := rloaded.state
    let rrollup := rs.effStatusAll
    let rpresent := rs.presentIssues
    let redges := rs.presentEdges
    let rpe := rs.parentEdges
    let rcyc ← bench 120 (fun _ =>
      (State.cyclesFastWith rpresent redges EdgeKind.Blocks).length
      + (State.precCyclesFastWith rrollup rpresent redges rpe rs).length)
    certScaleOk := certScaleOk
      && State.cyclesCertAcceptedWith rpresent redges EdgeKind.Blocks
      && State.precCyclesCertAcceptedWith rrollup rpresent redges rpe rs
    -- provenanceMap is near-linear (filterMap + mergeSort + a single grouped
    -- fold); reps sized so the small scale clears the 30ms floor (de-masked).
    let prov ← bench 800 (fun _ => (provenanceMap loaded.ops).toList.length)
    let uni ← bench (8 * reps) (fun _ =>
      (unionLines (segs.head?.map (·.bytes) |>.getD ByteArray.empty)
        (segs.head?.map (·.bytes) |>.getD ByteArray.empty)).size)
    -- the CLI per-row render path (ADR-0023/0024): the `list`/`stats`/`doctor`
    -- rows read each issue's derived fields through the once-built `ViewIndex`
    -- (issueData/effStatus/isEpic/ready/blocked/deferred/blockers/dependents/
    -- prov) — O(1)/O(deg) per issue. Before that routing each was an O(N)
    -- `AMap.find` / O(E) edge-filter, so rendering N rows was Θ(N²)/Θ(N·E). A
    -- revert to a raw accessor turns this row quadratic and the ratio jumps.
    -- reps sized so the small scale clears ratioRow's 30ms floor (de-masked).
    let v := Tl.Cli.View.ofLoaded ⟨"", ".tl"⟩ loaded synthNow none
    let row ← bench 1200 (fun _ =>
      present.foldl (fun acc i =>
        acc + (v.issueData i).priorityOf.val + (v.effStatus i).value.toNat
        + (if v.isEpic i then 1 else 0) + (if v.ready i then 1 else 0)
        + (if v.blocked i then 1 else 0) + (if v.deferred i then 1 else 0)
        + (v.blockers i).length + (v.dependents i).length
        + ((v.provFor i).createdAt.getD 0) % 7) 0)
    -- the tree render's per-visible canonical-parent (cmdList `isRoot`): the
    -- parent-by-child bucket + the edge-tag hash (`maxTag`) — O(deg) per issue.
    -- A revert to the spec `parentsOf`/`tagsOf` scans is O(E) per issue ⇒ Θ(N·E).
    let canon ← bench 2500 (fun _ =>
      present.foldl (fun acc i =>
        acc + (match Tl.Cli.canonicalParentE v i with | some _ => 1 | none => 0)) 0)
    -- the dep-path witness extractor (`blocksPath`) over a wide blocks graph: a round
    -- whose frontier expands to a wide layer with `n` distinct successors and
    -- duplicate in-edges (`wideOps`). The retired engine was Θ(n²) here — the round's
    -- list `dedup` over the distinct successors and the per-discovered-node `parentOf`
    -- frontier rescan; the shipped engine (one `bfsStepFn` HashSet fold + the one-pass
    -- `firstPred` index, over the bucketed `blocksSuccB`) is O(V+E). A revert to the
    -- list `dedup`, the `parentOf` rescan, or the un-indexed successor turns this row
    -- quadratic and the ratio jumps. Measured on the compiled kernel (not the
    -- interpreter), which is the tier this bound is asserted at (ADR-0023).
    let wsegs := segsOf (wideOps n)
    let (wloaded, _) := materializeCached wsegs none false (some synthNow) (some stem)
    let ws := wloaded.state
    let wa := synthId 0
    let wb := synthId (2 * n)
    let wide ← bench 700 (fun _ => ((ws.blocksPath wa wb).map (·.length)).getD 0)
    -- the `why` blocker-cone over the wide graph: `why a` is the full transitive live
    -- blocker set (X ∪ Y = all 2n nodes over 3n edges). whyFastH runs the O(V+E)
    -- frontier engine over the bucket-backed `liveSuccB` (the `btgt` target bucket +
    -- hashed discharge), built once like the view index. The retired `liveSuccE`
    -- rescanned `presentEdges` per cone node (O(K·E)); a revert to that per-node edge
    -- filter turns this row quadratic and the ratio jumps. Buckets hoisted out of the
    -- loop so the row measures the cone traversal, not the one-time index build. Reps
    -- sized so the small scale clears ratioRow's 30ms floor (de-masked) — the cone
    -- traversal is sub-µs/call, so it needs many reps; re-tune if hardware shifts.
    let wbtgt := State.blocksByTarget ws.presentEdges
    let wpset := hashSetOf ws.presentIssues
    let wmh := hashAssoc (ws.effStatusAll).toList
    let wwhy ← bench 250000 (fun _ =>
      (State.whyFastH wbtgt wpset wmh ws ws.presentIssues.length wa).length)
    -- the OR-Set tombstone-probe enumeration (the load-bearing fix): the edge
    -- set with n adds and n/2 tombstones. `presentEdges` = `presentElements`
    -- now merge-joins the add map against the tombstone map (O(adds+removed));
    -- the retired per-add `removedOf` probe was Θ(adds×removed), so a revert
    -- turns this row quadratic and the ratio jumps. This is the only row that
    -- exercises a tombstone-heavy OR-Set (every other fixture is add-only).
    -- Reps sized so the small scale clears ratioRow's 30ms floor with margin
    -- (de-masked): below the floor the ×12 check degrades to the 30ms backstop
    -- and a Θ(adds×removed) revert could sneak under it — the enumeration is a
    -- few µs/call, so it needs many reps; re-tune if hardware shifts.
    let tsegs := segsOf (tombstoneOps n)
    let (tloaded, _) := materializeCached tsegs none false (some synthNow) (some stem)
    let tstate := tloaded.state
    let tomb ← bench 5000 (fun _ => tstate.presentEdges.length)
    -- the *within-element* tombstone probe (the residual the cross-element
    -- merge-join missed): one edge with n add-tags and n tombstones at a single
    -- key. `entryLive` merge-joins the tag list against the tombstone set within
    -- the element (O(n)); the retired per-tag `∉` FinSet scan was Θ(n²), so a
    -- revert turns this row quadratic and the ratio jumps. Reps sized so the
    -- small scale clears ratioRow's 30ms floor with margin (the enumeration over
    -- a single element is a few µs/call); re-tune if hardware shifts.
    let wtsegs := segsOf (repeatReAddOps n)
    let (wtloaded, _) := materializeCached wtsegs none false (some synthNow) (some stem)
    let wtstate := wtloaded.state
    let wtomb ← bench 2500 (fun _ => wtstate.presentEdges.length)
    results := results ++ [(n, [("cold batched fold", cold),
      ("warm cached materialize", warm),
      ("fast ready queue", rdy),
      ("fast diagnostics (SCC machinery)", cyc),
      ("giant-SCC diagnostics (machinery)", rcyc),
      ("provenance map", prov), ("sync line-union", uni),
      ("cli per-row projections (issueRow fields)", row),
      ("cli tree canonical-parent per row", canon),
      ("dep-path blocksPath (wide graph)", wide),
      ("why blocker-cone (wide graph)", wwhy),
      ("or-set tombstone-probe enumeration (presentEdges)", tomb),
      ("or-set within-element tombstone merge (presentEdges)", wtomb)])]
  match results with
  | [(_, small), (_, big)] =>
    for ((name, tS), (_, tB)) in small.zip big do
      o := o ++ [ratioRow name tS tB]
    -- the full diagnostics command path = view scans + SCC machinery,
    -- pinned by an explicit wall-clock ceiling as a conservative backstop.
    -- On these fixtures the accepted witness-grouping residual contributes
    -- nothing; whether the path can graduate to a ratio row awaits
    -- re-measurement now that the view scans are one-pass.
    let fullSmall := ((fulls.head?).map (·.2)).getD 0
    let fullBig := (fulls.getLast?.map (·.2)).getD 0
    o := o ++ [check
      s!"diagnostics command path (views + SCC) ≤ 2500ms absolute ceiling (small {fullSmall}ms, big {fullBig}ms)"
      (fullBig ≤ 2500) s!"small={fullSmall}ms big={fullBig}ms"]
    o := o ++ [check
      "certificate accepted at both perf scales (healthy + giant-SCC ring, all graphs)"
      certScaleOk]
    return o ++ [← rollupDiamondPerf]
  | _ => return [{ name := "perf scaling setup", passed := false,
                   msg := s!"expected two scales, got {results.length}" }]

/-- Guards for the proved-fast primitives, whose revert is behavior-invisible: a
    dropped native String comparator decides the same `Prop`, and a swapped cache
    content hash produces a valid (just slower) digest — so every correctness
    test stays green while a constant factor regresses. An op-count / ratio row
    cannot see a constant factor (same complexity class), so these are the
    ADR-0023 "assumed tier, recorded + latency-guarded" checks. Re-tune the
    String ceiling if hardware shifts (it is sized well above honest variance and
    well below the allocation-bound slow form, like the diagnostics rows). -/
def perfPrimitiveTests : IO (List Outcome) := do
  -- (1) the native String comparison path (`TotalOrd.le`/`decEq` routed to core's
  -- extern `String.decLE`/`String.decEq`). The fallback — a `≤`-derived two-walk
  -- `decEq`, and a `List Char` re-materialization per order compare — allocates
  -- on every comparison: invisible to a ratio (same `O(N log N)`), caught only by
  -- an absolute ceiling. N² comparisons over distinct 16-char Crockford keys run
  -- ~80ms native; the allocation-bound slow form is a large multiple of that.
  let n := 2000
  let keys := (List.range n).map (fun k => toCrockford (10 ^ 18 + k * 2654435761) 16)
  let (_, cmpMs) ← timeMs (do
    let mut acc := 0
    for a in keys do
      for b in keys do
        if Tl.Crdt.TotalOrd.le a b then acc := acc + 1
    pure acc)
  -- (2) the cache's content hash: core's native `ByteArray.hash` over the
  -- pure-Lean SHA-256 it replaced. A machine-independent ratio — both run here on
  -- one machine — pins the fast-hash advantage that justifies the cache using it;
  -- a revert to a slow hash collapses the ratio. ~2.5MB, the warm-cache size.
  -- The native hash is ~9× faster, so a handful of its reps land in the timer
  -- noise where a few ms of OS jitter swings the ratio (the source of past
  -- flakiness); give it enough reps to clear the floor, compare per call by
  -- cross-multiplying the rep counts (no integer division), and assert a ≥4×
  -- margin — well under the ~9× real gap, well over the ~1× a revert collapses to.
  let big := ByteArray.mk (Array.replicate 2500000 (0x61 : UInt8))
  let hashReps := 40
  let shaReps := 5
  let (_, byteHashMs) ← timeMs (do
    let mut acc := 0
    for _ in [0:hashReps] do acc := acc + (ByteArray.hash big).toNat
    pure (acc % 7))
  let (_, shaMs) ← timeMs (do
    let mut acc := 0
    for _ in [0:shaReps] do acc := acc + (Tl.Hash.Sha256.digest big).size
    pure (acc % 7))
  return [
    check s!"native String compare stays fast: {n}² TotalOrd.le ≤ 800ms ({cmpMs}ms)"
      (cmpMs ≤ 800)
      s!"{cmpMs}ms — a revert to the ≤-derived decEq / per-compare List-Char decLE allocates per comparison",
    check s!"cache hash on native ByteArray.hash, ≥4× faster per call than SHA-256 (hash {byteHashMs}ms/{hashReps}, sha {shaMs}ms/{shaReps})"
      (shaMs * hashReps ≥ 4 * byteHashMs * shaReps)
      s!"hash={byteHashMs}ms/{hashReps} sha={shaMs}ms/{shaReps} — the fast content-hash advantage the cache relies on"]

/-- End-to-end binary latency (ADR-0023 §2: "End-to-end is mandatory"). In-process
    profiles mispredict the compiled binary — the dominant warm-read cost is the
    parse + decode/fold, not the in-process view work — so the net must time
    `./.lake/build/bin/tl` on a scaled repo, not a harness. Warm `tl list` over
    500 vs 2000 ops; the ×4-op growth ratio pins the real per-command cost class
    (parse + fold/decode + view + render) independent of the machine. The
    synthetic segment is past-dated, so it folds as a foreign segment with no
    skew deferral (ADR-0007); a guard row asserts it actually folded (else the
    timing would be a vacuous empty-repo read). -/
def perfBinaryTests : IO (List Outcome) := do
  let exe := (← IO.currentDir) / ".lake" / "build" / "bin" / "tl"
  unless ← exe.pathExists do
    return [{ name := "end-to-end binary latency", passed := false,
              msg := "run `lake build` first: .lake/build/bin/tl missing" }]
  let listArgs (dir : String) : Array String :=
    #["list", "--all", "--flat", "--limit", "0", "--dir", dir]
  -- (best warm ms over 3 runs, line count of the rendered list)
  let run (n : Nat) (populate : System.FilePath → Nat → IO Unit) : IO (Nat × Nat) := do
    let root ← IO.FS.createTempDir
    let dir := (root / ".tl").toString
    let _ ← IO.Process.output { cmd := exe.toString, args := #["init", "--dir", dir] }
    let log := System.FilePath.mk dir / "log"
    IO.FS.createDirAll log
    populate log n
    -- warm-up: the first read folds cold and writes the cache; capture its output
    -- for the fold-correctness guard
    let warm ← IO.Process.output { cmd := exe.toString, args := listArgs dir }
    unless warm.exitCode == 0 do throw (IO.userError warm.stderr)
    let lines := (warm.stdout.splitOn "\n").length
    let mut best := 1000000
    for _ in [0:3] do
      let (out, ms) ← timeMs (IO.Process.output { cmd := exe.toString, args := listArgs dir })
      unless out.exitCode == 0 do throw (IO.userError out.stderr)
      unless out.stdout == warm.stdout do
        throw (IO.userError s!"warm listing differs from cold output on the {n}-scale fixture")
      best := min best ms
    return (best, lines)
  let workload (log : System.FilePath) (n : Nat) : IO Unit :=
    IO.FS.writeFile (log / (stem ++ ".jsonl"))
      (String.join ((synthOps n 1000000000000).map (fun p => renderLine p ++ "\n")))
  let populate (manyReplicas : Bool) (log : System.FilePath) (n : Nat) : IO Unit := do
    let mut mixed := #[]
    let now ← nowMs
    for i in [0:n] do
      let replica := if manyReplicas then i + 1 else 1
      let record : ParsedOp := {
        v := 1, op := .create (synthId i) { title := some "scale" }
        stamp := ⟨now * 2^16, replica, i⟩, actor := none }
      let line := renderLine record ++ "\n"
      if manyReplicas then
        IO.FS.writeFile (log / (toCrockford replica 13 ++ ".jsonl")) line
      else
        mixed := mixed.push line
        let future := { record with stamp := { record.stamp with hlc := (now + 2 * skewWindowMs) * 2^16 } }
        mixed := mixed.push (renderLine future ++ "\n")
    unless manyReplicas do IO.FS.writeFile (log / (toCrockford 1 13 ++ ".jsonl")) (String.join mixed.toList)
  -- Keep the rendered set fixed while growing document bytes. A warm listing
  -- hashes both logs but should skip the heavy JSON bodies in both stores.
  let documents (log : System.FilePath) (size : Nat) : IO Unit := do
    let text := String.ofList (List.replicate size 'x')
    let records := (List.range 128).map fun i =>
      let record : ParsedOp := {
        v := 1, op := .create (synthId i) { title := some "doc", description := some (some text) }
        stamp := ⟨1000000000000 * 2^16, 1, i⟩, actor := none }
      renderLine record ++ "\n"
    IO.FS.writeFile (log / (toCrockford 1 13 ++ ".jsonl")) (String.join records)
  let (light, _) ← run 128 documents
  let (heavy, heavyLines) ← run 16384 documents
  let (small, _) ← run 500 workload
  let (big, bigLines) ← run 2000 workload
  let mut scaling := []
  for (name, many, n) in [("replica count", true, 100), ("deferred lines", false, 500)] do
    let (a, _) ← run n (populate many)
    let (b, lines) ← run (4*n) (populate many)
    scaling := scaling ++ [ratioRow ("warm binary list by " ++ name) a b,
      check ("warm binary list folds the scaled " ++ name ++ " fixture") (lines ≥ 4*n)]
  return [
    check "end-to-end binary: the scaled repo folds (guard against a vacuous timing)"
      (bigLines ≥ 2000) s!"`list --all` emitted {bigLines} lines (expected ≥ 2000)",
    check s!"warm listing skips large documents ({light}ms vs {heavy}ms)"
      (heavyLines ≥ 128 && heavy ≤ 4 * light)
      s!"128 issues with 128-byte vs 16-KiB descriptions took {light}ms vs {heavy}ms",
    ratioRow "end-to-end binary `tl list` (compiled, warm)" small big] ++ scaling

end Tl.Tests
