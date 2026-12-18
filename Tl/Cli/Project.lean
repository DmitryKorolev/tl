/-
`Tl.Cli.Project` — the read view and the `--json` issue projections
(ADR-0003 §json, ADR-0008 §provenance, ADR-0020).

`View` is what every command works from: located dirs, the materialized log,
the injected `now`, and this working copy's replica when known. The issue
object is built here once — scalars by their field-table names, the derived
projections (`effectiveStatus`, `isEpic`/`ready`/`blocked`/`deferred`), the
fold-time provenance timestamps (`createdAt` = the create op's HLC;
`updatedAt` = max over the issue's scalar writes and note additions; `closedAt` = the winning
terminal status write; `claimedAt` = the winning status write when it was a claim), the
`dependencies` edge array with the canonical `parent`, and the `provenance`
trust block. Omit-empty throughout (ADR-0020), with `provenance.createdBy`
and `claim.currentAssignee` as the pinned `|null` exceptions.
-/
import Tl.Store.Lock
import Tl.Crdt.MapFold
import Tl.Format.Ids
import Tl.Cli.Envelope
import Tl.Cli.Sanitize
import Tl.Kernel.Rollup
import Tl.Kernel.RollupFast
import Tl.Kernel.Ready
import Tl.Kernel.ReadyFast
import Tl.Kernel.Cycles
import Tl.Kernel.CyclesFast
import Tl.Kernel.CanonParent

namespace Tl.Cli

open Tl.Store
open Tl.Kernel
open Tl.Format
open Tl.Crdt
open Lean (Json)

def jnum (n : Nat) : Json := Json.num ⟨n, 0⟩

/-- HLC → ISO-8601 UTC with forced millisecond precision (the ADR-0020
    timestamp form; the HLC's physical component is the instant). -/
def hlcIso (hlc : Nat) : String :=
  let s := Time.isoOfEpochMs (hlc / 2 ^ 16)
  if s.toList.contains '.' then s else (s.dropEnd 1).toString ++ ".000Z"

/-! ## Fold-time provenance (ADR-0008)

Rule: every cross-op recency comparison uses the full `Stamp` order — the
LWW order on `(hlc, replica, nonce)` — never the bare HLC. Two replicas can
write lifecycle ops at the same HLC; the materialized state is decided by
the full triple, and a projection comparing bare HLCs would disagree with it
(a closed issue rendered without `closedAt`). Rendered timestamps then take
the *winning stamp's* HLC. -/

@[instance_reducible] private def reverseCreateOrder : TotalOrd (Stamp × Option String) where
  le a b := TotalOrd.le b a
  decLe a b := inferInstanceAs (Decidable (TotalOrd.le b a))
  le_refl := TotalOrd.le_refl
  le_trans hab hbc := TotalOrd.le_trans hbc hab
  le_antisymm hab hba := TotalOrd.le_antisymm hba hab
  le_total a b := (TotalOrd.le_total a b).symm

structure Prov where
  /-- Earliest create stamp, with the actor breaking an exact stamp tie. -/
  created : Option (Stamp × Option String) := none
  lastClaim : Option Stamp := none

private def Prov.merge (a b : Prov) : Prov :=
  { created := optCombine (@TotalOrd.tmax _ reverseCreateOrder) a.created b.created
    lastClaim := optCombine TotalOrd.tmax a.lastClaim b.lastClaim }

private theorem Prov.merge_comm (a b : Prov) : a.merge b = b.merge a := by
  cases a
  cases b
  unfold Prov.merge
  rw [optCombine_comm (@TotalOrd.tmax_comm _ reverseCreateOrder),
    optCombine_comm (@TotalOrd.tmax_comm Stamp _)]

private theorem Prov.merge_assoc (a b c : Prov) :
    (a.merge b).merge c = a.merge (b.merge c) := by
  cases a
  cases b
  cases c
  unfold Prov.merge
  rw [optCombine_assoc (@TotalOrd.tmax_assoc _ reverseCreateOrder),
    optCombine_assoc (@TotalOrd.tmax_assoc Stamp _)]

private def provenanceWrite (p : ParsedOp) : Option (IssueId × Prov) :=
  match p.op with
  | .create i _ => some (i, { created := some (p.stamp, p.actor) })
  | .claim i _ => some (i, { lastClaim := some p.stamp })
  | _ => none

private def provenanceStep (id : IssueId) (current : Prov) (p : ParsedOp) : Prov :=
  match provenanceWrite p with
  | some (target, delta) => if target == id then current.merge delta else current
  | none => current

/-- One pass over the log for one issue's provenance. -/
def provenanceOf (ops : List ParsedOp) (id : IssueId) : Prov :=
  ops.foldl (provenanceStep id) {}

/-- The create and claim provenance for a fixed set of operations is independent
    of the order in which replicas supply them. -/
theorem provenanceOf_perm {ops other : List ParsedOp} (h : ops.Perm other) (id : IssueId) :
    provenanceOf ops id = provenanceOf other id := by
  unfold provenanceOf
  apply h.foldl_eq'
  intro x _ y _ z
  unfold provenanceStep
  split <;> split <;> try rfl
  repeat' first | split | rfl
  rw [Prov.merge_assoc, Prov.merge_assoc]
  congr 1
  exact Prov.merge_comm _ _

/-- Group the provenance writes by issue and combine each group in one
    canonical, sort-and-collapse pass. -/
def provenanceMap (ops : List ParsedOp) : AMap IssueId Prov :=
  AMap.ofEntries Prov.merge (ops.filterMap provenanceWrite)

/-- The batched provenance map used by the CLI is invariant under operation
    permutation, including its attribution for exact create-stamp ties. -/
theorem provenanceMap_perm {ops other : List ParsedOp} (h : ops.Perm other) :
    provenanceMap ops = provenanceMap other := by
  apply AMap.ext
  intro id
  unfold provenanceMap
  rw [AMap.ofEntries_find Prov.merge_comm Prov.merge_assoc,
    AMap.ofEntries_find Prov.merge_comm Prov.merge_assoc]
  exact AMap.combFold_perm Prov.merge_comm Prov.merge_assoc (h.filterMap _) none

/-- One issue's provenance from the batched map (absent ⇒ no ops touched it). -/
def provOf (m : AMap IssueId Prov) (i : IssueId) : Prov := (m.find i).getD {}

/-- The per-query indexed views (ADR-0024): O(1)-amortized hash/bucket copies of
    the view's list-backed collections, built once per command and discarded.
    Each probe is proved pointwise-equal to the spec accessor it replaces
    (`getElem?_hashAssoc_amap` / `getD_bucketBy` / `contains_hashSetOf_present`,
    plus the `ReadyFast` bridges), so routing a per-issue read through it leaves
    every rendered value byte-identical while turning the O(N)-find / O(E)-filter
    per issue into an O(1)/O(deg) lookup — the per-row Θ(N²)/Θ(N·E) command-path
    cost class (ADR-0023 §3). -/
structure ViewIndex where
  /-- `state.data` as a hash map (`issueDataH_eq` ⇒ `issueData`). -/
  dataH : Std.HashMap IssueId IssueData
  /-- The rollup map as a hash map (`getElem?_hashAssoc_amap` ⇒
      `effStatusWith`/`effClosedWith`). -/
  rollupH : Std.HashMap IssueId Status
  /-- The present issues as a hash set (`contains_hashSetOf_present` ⇒ `hasIssue`). -/
  presentH : Std.HashSet IssueId
  /-- `Blocks` edges bucketed by target — each issue's blockers
      (`blocksByTarget_eq` ⇒ `blockersOfE`). -/
  btgt : Std.HashMap IssueId (List IssueId)
  /-- `Blocks` edges bucketed by source — each issue's dependents
      (`blocksBySource_eq` ⇒ `dependentsOfE`). -/
  bsrc : Std.HashMap IssueId (List IssueId)
  /-- Parent edges bucketed by parent — each issue's children
      (`getD_bucketBy` ⇒ `kidsOfEdges`). -/
  pbk : Std.HashMap IssueId (List IssueId)
  /-- Parent edges bucketed by child — each issue's parents (the canonical-parent
      candidates and the multi-parent count; `getD_bucketBy` over swapped pairs). -/
  pbc : Std.HashMap IssueId (List IssueId)
  /-- The provenance map as a hash map (`getElem?_hashAssoc_amap` ⇒ `provOf`). -/
  provH : Std.HashMap IssueId Prov
  /-- The edge OR-Set's add-tags, keyed by edge — a hash copy of
      `state.edges.adds`, so `edgeTags[e]?.getD ∅ = state.edges.tagsOf e`. The
      canonical-parent tie-break (`canonicalParentE`'s `maxTag`) reads it per
      candidate; the spec `tagsOf` is an O(E) `AMap.find`, and the tree's
      `isRoot` runs it per visible issue (Θ(N·E)). -/
  edgeTags : Std.HashMap Edge (FinSet Stamp)
  /-- The edge OR-Set's tombstones, keyed by edge — a hash copy of
      `state.edges.removed`, so `edgeRemoved[e]?.getD ∅ = state.edges.removedOf e`.
      The canonical-parent rank is over *live* tags (`maxLiveFold`); the
      tombstones of an edge are needed alongside its add-tags to drop the
      superseded ones (ADR-0003 §4 "surviving"). -/
  edgeRemoved : Std.HashMap Edge (FinSet Stamp)
  /-- Each present id's shortest unambiguous display-prefix length (`shortIdLens`
      over `present`) — `View.shortId` renders `tl-` + that many chars. Display
      only; JSON keeps the full id (ADR-0020). -/
  shortLen : Std.HashMap IssueId Nat

/-- The display floor for a short id: at least this many id chars after `tl-`
    (git-short-hash style — keeps ids visually stable and typable; collisions
    extend past it). -/
def shortIdFloor : Nat := 4

/-- Each id's shortest unambiguous prefix length over `ids` (the present set —
    what input resolution disambiguates against, `resolveToken`). Sorted
    lexicographically (`TotalOrd.le`), the longest prefix any id shares with
    another is shared with a sorted neighbor, so one char past the max neighbor
    LCP is unique; floored at `shortIdFloor`, capped at the id length. Built once
    per view (O(N log N)); `View.shortId` reads it O(1). -/
def shortIdLens (ids : List IssueId) : Std.HashMap IssueId Nat := Id.run do
  let arr := (ids.mergeSort (fun a b => decide (TotalOrd.le a b))).toArray
  let n := arr.size
  let getAt := fun k => (arr[k]?).getD ""
  let lcp := fun (a b : String) =>
    ((a.toList.zip b.toList).takeWhile (fun p => p.1 == p.2)).length
  let mut m : Std.HashMap IssueId Nat := ∅
  for k in [0:n] do
    let id := getAt k
    let prev := if k == 0 then 0 else lcp id (getAt (k - 1))
    let next := if k + 1 == n then 0 else lcp id (getAt (k + 1))
    let need := Nat.max (Nat.max prev next + 1) shortIdFloor
    m := m.insert id (Nat.min need id.length)
  return m

/-- Build the indexed views once from a view's already-materialized collections
    (ADR-0024 "build once, read many"). Pass the same `rollup`/`present`/`edges`/
    `pedges`/`prov` the base `View` fields hold, so each hashed probe equals its
    spec accessor over those lists. -/
def ViewIndex.of (data : AMap IssueId IssueData) (rollup : AMap IssueId Status)
    (present : List IssueId) (edges : List Edge) (pedges : List (IssueId × IssueId))
    (prov : AMap IssueId Prov) (edgeAdds edgeRemoved : List (Edge × FinSet Stamp)) : ViewIndex :=
  { dataH := Tl.Kernel.hashAssoc data.toList
    rollupH := Tl.Kernel.hashAssoc rollup.toList
    presentH := Tl.Kernel.hashSetOf present
    btgt := State.blocksByTarget edges
    bsrc := State.blocksBySource edges
    pbk := Tl.Kernel.bucketBy pedges
    pbc := Tl.Kernel.bucketBy (pedges.map (fun p => (p.2, p.1)))
    provH := Tl.Kernel.hashAssoc prov.toList
    edgeTags := Tl.Kernel.hashAssoc edgeAdds
    edgeRemoved := Tl.Kernel.hashAssoc edgeRemoved
    shortLen := shortIdLens present }

/-- A command's read view. -/
structure View where
  private mk ::
  dirs : Dirs
  loaded : Loaded
  now : Nat
  replica : Option Tl.Clock.Replica
  /-- The batched rollup map (ADR-0003 rollup recursion shape), computed once per view:
      every per-row effectiveStatus/readiness read goes through it
      (`effStatusWith_eq` — pointwise the spec, so nothing observable moves). -/
  rollup : AMap IssueId Status
  /-- The present issues, hoisted once per view — `presentElements` is a single
      O(N) pass for the issue OR-Set (no tombstones; `b0f3ff5` retired the old
      Θ(N²) re-`find`-per-key form), and the diagnostics (`cyclesFast`/
      `precCyclesFast`) and `stats`/`doctor` each re-derived it independently.
      Shared here so a command pays it once (`cyclesFastWith`/`precCyclesFastWith`
      consume it). -/
  present : List IssueId
  /-- The present edges, hoisted once per view — the spec re-derives them
      inside every `blockersOf`/`isEpic` call, O(E²) per row (the profile's
      whole remaining `list` cost). Row helpers read `blockersOfE`-style
      views, each rfl-equal to the spec at this list. -/
  edges : List Edge
  /-- The hoisted `(parent, child)` view (`parentEdges`), for per-row
      epic-ness (`kidsOfEdges_parentEdges`). -/
  pedges : List (IssueId × IssueId)
  /-- The batched provenance map — one log pass per view instead of one per
      rendered row (`provenanceMap` mirrors `provenanceOf` arm-for-arm). -/
  prov : AMap IssueId Prov
  /-- The indexed views (ADR-0024): hash/bucket copies of `data`/`rollup`/
      `present`/`edges`/`pedges`/`prov`, built once per command so the per-row
      projections read each issue O(1)/O(deg) instead of O(N)/O(E). Built by
      `ViewIndex.of` from the same lists the fields above hold. -/
  idx : ViewIndex
  /-- A read-time refresh that could not run (no git, read-only FS): the read
      still served — a moment stale — and this carries the disclosure
      (ADR-0008 loud-not-silent; ADR-0016 §3 `RefreshOutcome.degraded`). `none`
      on the steady-state path. Write echoes leave it `none` (the write path
      surfaces its own pre-transact refresh degrade inline). -/
  refreshNote : Option String := none

/- View-construction note (an accepted cost): every command builds all the
   hoisted views eagerly, including single-issue reads and write echoes —
   each build is one pass, and `tl close` pays it three times (the
   pre-state view and `unblocksFast`'s two queues). The `present`/`edges`
   scans are now one-pass O(N + Σtags·|removed|) OR-Set enumerations
   (`presentElements` linearized in `b0f3ff5`; the issue OR-Set has no removes, so
   `present` is O(N); `edges` carries the dep/label tombstones); hoisting them here
   means a command pays each once rather than per diagnostic/per row. -/

def View.state (v : View) : State := v.loaded.state

/-- **The one production constructor for a view's hoisted fields.** Every
    command's view — the read path, the post-write echo, and `doctor`'s
    diagnostic view — derives
    `rollup`/`present`/`edges`/`pedges`/`prov` and the indexed copies from the
    same inputs here. Listings can supply cached provenance. Full views derive
    it from the log. The state-derived fields cannot
    drift between the three call sites, and the *relationship* between a field
    and the state it summarizes becomes a property of one pure function rather
    than of three hand-copied `let` chains. `View.rollup_ofLoaded` is what the
    read-facet bound (`readyFacets_cannot_widen`) needs to discharge its
    hypothesis: a view built here always carries the batched rollup *of its own
    state*, which is the map `State.readyFast_eq` is stated at.

    `View` keeps a public structure constructor (the test suite builds views
    directly, with fields it chooses), so "one constructor" is a property of the
    production call graph, not of the type — which is why the bounds below are
    stated *about* `View.ofLoaded` rather than about an arbitrary `View`.

    Each collection is bound once and shared with `ViewIndex.of`, so building a
    view stays one pass per collection. -/
def View.ofLoaded (dirs : Dirs) (loaded : Loaded) (now : Nat)
    (replica : Option Tl.Clock.Replica) (refreshNote : Option String := none)
    (prov : AMap IssueId Prov := provenanceMap loaded.ops) : View :=
  let st := loaded.state
  let rollup := st.effStatusAll
  let present := st.presentIssues
  let edges := st.presentEdges
  let pedges := State.parentEdgesFast st
  { dirs, loaded, now, replica, rollup, present, edges, pedges, prov,
    idx := ViewIndex.of st.data rollup present edges pedges prov
             st.edges.adds.toList st.edges.removed.toList,
    refreshNote }

/-- A constructed view's `rollup` is the batched rollup of *its own* state — the
    invariant the three construction sites used to carry only by inspection. -/
theorem View.rollup_ofLoaded (dirs : Dirs) (loaded : Loaded) (now : Nat)
    (replica : Option Tl.Clock.Replica) (refreshNote : Option String)
    (prov : AMap IssueId Prov := provenanceMap loaded.ops) :
    (View.ofLoaded dirs loaded now replica refreshNote prov).rollup
      = (View.ofLoaded dirs loaded now replica refreshNote prov).state.effStatusAll := rfl

/-- Companion field bridges, one per hoisted collection, so a per-row projection
    reads the view it claims to. `present` and `edges` are the state's own
    fields. `pedges` is the *fast* parent-edge form, so it is the one field in
    this block whose bridge is a kernel refinement (`State.parentEdgesFast_eq`)
    rather than `rfl`. `prov` is derived from the loaded op log rather than from
    the state, so its bridge names those ops and goes no further: that
    `provenanceMap` mirrors the per-row `provenanceOf` merge for merge is pinned by
    a property row in `Tests/CliTests.lean`, not by a theorem, and this bridge
    does not supply it. -/
theorem View.present_ofLoaded (dirs : Dirs) (loaded : Loaded) (now : Nat)
    (replica : Option Tl.Clock.Replica) (refreshNote : Option String)
    (prov : AMap IssueId Prov := provenanceMap loaded.ops) :
    (View.ofLoaded dirs loaded now replica refreshNote prov).present
      = (View.ofLoaded dirs loaded now replica refreshNote prov).state.presentIssues := rfl

theorem View.edges_ofLoaded (dirs : Dirs) (loaded : Loaded) (now : Nat)
    (replica : Option Tl.Clock.Replica) (refreshNote : Option String)
    (prov : AMap IssueId Prov := provenanceMap loaded.ops) :
    (View.ofLoaded dirs loaded now replica refreshNote prov).edges
      = (View.ofLoaded dirs loaded now replica refreshNote prov).state.presentEdges := rfl

theorem View.pedges_ofLoaded (dirs : Dirs) (loaded : Loaded) (now : Nat)
    (replica : Option Tl.Clock.Replica) (refreshNote : Option String)
    (prov : AMap IssueId Prov := provenanceMap loaded.ops) :
    (View.ofLoaded dirs loaded now replica refreshNote prov).pedges
      = (View.ofLoaded dirs loaded now replica refreshNote prov).state.parentEdges :=
  Tl.Kernel.State.parentEdgesFast_eq _

theorem View.prov_ofLoaded (dirs : Dirs) (loaded : Loaded) (now : Nat)
    (replica : Option Tl.Clock.Replica) (refreshNote : Option String) :
    (View.ofLoaded dirs loaded now replica refreshNote).prov
      = provenanceMap (View.ofLoaded dirs loaded now replica refreshNote).loaded.ops := rfl

/-! ## Indexed-view row accessors (ADR-0024)

Each reads the once-built `ViewIndex` and equals — pointwise — the spec accessor
it replaces (the bridge named in each comment), so every routed render stays
byte-identical while the per-issue read drops from O(N)/O(E) to O(1)/O(deg).
Routed through by `issueRow`/`issueObj`/`issueLine`, `Render`'s
`displayState`/`styledLine`/`styledShow`/`treeLines`, and the `list`/`stats`/
`doctor` aggregates — the per-row Θ(N²)/Θ(N·E) cost class (ADR-0023). -/

/-- `s.issueData i` via the data hash (`issueDataH_eq`). -/
def View.issueData (v : View) (i : IssueId) : IssueData := (v.idx.dataH[i]?).getD IssueData.empty

/-- The `ofLoaded` bridge for the field the *facet predicates* read. `labelFacet`
    and `assigneeFacet` (`Tl/Cli/Commands/Lists.lean`) test `v.issueData i`, i.e. the
    index copy `v.idx.dataH`; this is what ties that copy to the state it claims
    to summarize, so their `pred` characterizations are statements about the
    view's own state and not about an index built from some other one. -/
theorem View.issueData_ofLoaded (dirs : Dirs) (loaded : Loaded) (now : Nat)
    (replica : Option Tl.Clock.Replica) (refreshNote : Option String) (i : IssueId)
    (prov : AMap IssueId Prov := provenanceMap loaded.ops) :
    (View.ofLoaded dirs loaded now replica refreshNote prov).issueData i
      = (View.ofLoaded dirs loaded now replica refreshNote prov).state.issueData i :=
  Tl.Kernel.State.issueDataH_eq _ i

/-- The short display id (ADR-0017 human surface; ADR-0018 ids): `tl-` + the
    shortest id prefix unambiguous over the present set, floored at
    `shortIdFloor`. Directly typable as a command argument — input resolution
    matches a prefix over the same present set (`resolveToken`). `--json` keeps
    the full id (the ADR-0020 contract): never depend on prefix length, which
    grows as issues are added. -/
def View.shortId (v : View) (i : IssueId) : String :=
  displayId (String.ofList (i.toList.take ((v.idx.shortLen[i]?).getD i.length)))
/-- `decide (s.hasIssue i)` via the present-issue set (`contains_hashSetOf_present`). -/
def View.has (v : View) (i : IssueId) : Bool := v.idx.presentH.contains i
/-- Status after epic rollup. Stored statuses retain the kernel's `Status`
    type so CLI summaries and status filters cannot accidentally use them. -/
structure EffectiveStatus where
  private mk ::
  value : Status
  deriving DecidableEq, Repr

def EffectiveStatus.Open : EffectiveStatus := ⟨.Open⟩
def EffectiveStatus.InProgress : EffectiveStatus := ⟨.InProgress⟩
def EffectiveStatus.Done : EffectiveStatus := ⟨.Done⟩
def EffectiveStatus.Cancelled : EffectiveStatus := ⟨.Cancelled⟩

def EffectiveStatus.ofWire? (raw : String) : Option EffectiveStatus :=
  (statusOfWire? raw).map EffectiveStatus.mk

def EffectiveStatus.wire (status : EffectiveStatus) : String := statusWire status.value

/-- `effStatusWith v.rollup s i` via the rollup hash. The fallback is
    reached only for an id absent from the rollup. -/
def View.effStatus (v : View) (i : IssueId) : EffectiveStatus :=
  ⟨(v.idx.rollupH[i]?).getD (v.state.effectiveStatus i)⟩

theorem View.effStatus_ofLoaded (dirs : Dirs) (loaded : Loaded) (now : Nat)
    (replica : Option Tl.Clock.Replica) (note : Option String) (i : IssueId)
    (prov : AMap IssueId Prov := provenanceMap loaded.ops) :
    ((View.ofLoaded dirs loaded now replica note prov).effStatus i).value = loaded.state.effectiveStatus i := by
  change ((hashAssoc loaded.state.effStatusAll.toList)[i]?).getD _ = _
  rw [getElem?_hashAssoc_amap]
  exact State.effStatusWith_eq loaded.state i

def View.effClosed (v : View) (i : IssueId) : Bool := (v.effStatus i).value.closed
/-- `provOf v.prov i` via the provenance hash. -/
def View.provFor (v : View) (i : IssueId) : Prov := (v.idx.provH[i]?).getD {}
/-- `kidsOfEdges v.pedges i` via the parent bucket (`getD_bucketBy`). -/
def View.kids (v : View) (i : IssueId) : List IssueId := (v.idx.pbk[i]?.getD []).reverse
/-- Is an epic (`!(kidsOfEdges …).isEmpty`). -/
def View.isEpic (v : View) (i : IssueId) : Bool := !(v.kids i).isEmpty
/-- `blockersOfE v.edges i` via the blocks-by-target bucket (`blocksByTarget_eq`). -/
def View.blockers (v : View) (i : IssueId) : List IssueId := (v.idx.btgt[i]?.getD []).reverse
/-- `dependentsOfE v.edges i` via the blocks-by-source bucket (`blocksBySource_eq`). -/
def View.dependents (v : View) (i : IssueId) : List IssueId := (v.idx.bsrc[i]?.getD []).reverse
/-- The issues symmetrically related to `i` — the other endpoint of every present
    `Related` edge touching it (the link drives nothing; it is filter/display only). -/
def View.relatedOf (v : View) (i : IssueId) : List IssueId :=
  v.edges.filterMap (fun (f, t, k) =>
    if k == EdgeKind.Related then (if f == i then some t else if t == i then some f else none) else none)
/-- The parents of `i` via the parent-by-child bucket (the canonical-parent
    candidates / the multi-parent count) — the swapped-pair `getD_bucketBy`. -/
def View.parents (v : View) (i : IssueId) : List IssueId := (v.idx.pbc[i]?.getD []).reverse
/-- `isReady`/`isReadyFast` via the hash/bucket views (`isReadyFastH_eq`). -/
def View.ready (v : View) (i : IssueId) : Bool :=
  State.isReadyFastH v.idx.presentH v.idx.rollupH v.idx.dataH v.idx.btgt v.idx.pbk v.state v.now i
/-- Both projections share the status rule. Look up blockers only for open issues. -/
@[inline] private def blockedUsing (data : IssueData) (blockers : IssueId → List IssueId)
    (discharged : IssueId → Bool) (i : IssueId) : Bool :=
  data.statusOf == .Open && (blockers i).any (fun b => !discharged b)

private def deferredAt (data : IssueData) (now : Nat) : Bool :=
  data.statusOf == .Open && match data.deferUntilOf with | some t => now < t | none => false

/-- `blockedOf v.rollup v.edges s i` — open with an undischarged blocker, every
    read hashed (`blockerDischargedH_eq`; `.any` is order-independent). -/
def View.blocked (v : View) (i : IssueId) : Bool :=
  blockedUsing (v.issueData i) v.blockers (State.blockerDischargedH v.idx.presentH v.idx.rollupH v.state) i
/-- `deferredOf s v.now i` — open with a future `deferUntil`, status/defer hashed. -/
def View.deferred (v : View) (i : IssueId) : Bool :=
  deferredAt (v.issueData i) v.now
private def duplicateTarget (data : IssueData) : Option IssueId :=
  match (data.metadata.find "duplicate-of").bind (·.value) with
  | some (some val) => if validId val then some val else none
  | _ => none

/-- `duplicateOf s i` via the data hash — the stored `duplicate-of` target. -/
def View.duplicateOf (v : View) (i : IssueId) : Option IssueId :=
  duplicateTarget (v.issueData i)
/-- The greatest surviving (live) add-tag of an edge, via the edge-tag and
    edge-tombstone hashes — the hoisted twin of the kernel `State.maxLiveTag`
    (`= v.state.maxLiveTag e`, `View.maxTag_eq`): `edgeTags[e]?.getD ∅ =
    v.state.edges.tagsOf e` and `edgeRemoved[e]?.getD ∅ = v.state.edges.removedOf
    e` (the `Edge`-keyed probes), and the fold is the kernel `State.maxLiveFold`.
    O(1) lookups vs the spec's O(E) `AMap.find`s. -/
def View.maxTag (v : View) (e : Edge) : Option Stamp :=
  State.maxLiveFold (v.idx.edgeTags[e]?.getD FinSet.empty) (v.idx.edgeRemoved[e]?.getD FinSet.empty)

def Prov.createdAt (pr : Prov) : Option Nat := pr.created.map (·.1.hlc)
def Prov.createdBy (pr : Prov) : Option String := pr.created.bind (·.2)
def Prov.createdReplica (pr : Prov) : Option Nat := pr.created.map (·.1.replica)

/-- Time of the winning terminal status write. An epic's derived rollup has
    no status write of its own and therefore no closure timestamp. -/
def statusClosedAt (data : IssueData) : Option Nat :=
  match data.status with
  | some (stamp, status) => if status.closed then some stamp.hlc else none
  | none => none

/-- Time of the winning status write when that write was a claim. -/
def Prov.claimedAt (pr : Prov) (data : IssueData) : Option Nat :=
  match data.status, pr.lastClaim with
  | some (winner, .InProgress), some claim =>
    if claim = winner then some winner.hlc else none
  | _, _ => none

theorem statusClosedAt_present_iff (data : IssueData) :
    (statusClosedAt data).isSome = true ↔ data.statusOf.closed = true := by
  unfold statusClosedAt IssueData.statusOf Reg.value
  cases data.status with
  | none => rfl
  | some entry =>
    obtain ⟨stamp, status⟩ := entry
    cases status <;> rfl

theorem Prov.claimedAt_eq_some_iff (pr : Prov) (data : IssueData) (hlc : Nat) :
    pr.claimedAt data = some hlc ↔
      ∃ stamp, data.status = some (stamp, .InProgress) ∧
        pr.lastClaim = some stamp ∧ stamp.hlc = hlc := by
  unfold Prov.claimedAt
  cases data.status with
  | none => simp only [reduceCtorEq, false_and, exists_false]
  | some entry =>
    obtain ⟨winner, status⟩ := entry
    cases status <;> cases pr.lastClaim <;> simp_all [Option.some.injEq, Prod.mk.injEq]


/-! ## Derived booleans (vision §states) -/

def blockedOf (m : AMap IssueId Status) (edges : List Edge) (s : State) (i : IssueId) : Bool :=
  blockedUsing (s.issueData i) (State.blockersOfE edges) (State.blockerDischargedWith m s) i

def deferredOf (s : State) (now : Nat) (i : IssueId) : Bool :=
  deferredAt (s.issueData i) now

theorem View.deferred_ofLoaded (dirs : Dirs) (loaded : Loaded) (now : Nat)
    (replica : Option Tl.Clock.Replica) (note : Option String) (i : IssueId)
    (prov : AMap IssueId Prov := provenanceMap loaded.ops) :
    (View.ofLoaded dirs loaded now replica note prov).deferred i = deferredOf loaded.state now i := by
  unfold View.deferred deferredOf
  rw [View.issueData_ofLoaded dirs loaded now replica note i prov]
  rfl

theorem View.blocked_ofLoaded (dirs : Dirs) (loaded : Loaded) (now : Nat)
    (replica : Option Tl.Clock.Replica) (note : Option String) (i : IssueId)
    (prov : AMap IssueId Prov := provenanceMap loaded.ops) :
    (View.ofLoaded dirs loaded now replica note prov).blocked i =
      blockedOf loaded.state.effStatusAll loaded.state.presentEdges loaded.state i := by
  unfold View.blocked blockedOf blockedUsing
  rw [View.issueData_ofLoaded dirs loaded now replica note i prov]
  change (_ && (((State.blocksByTarget loaded.state.presentEdges)[i]?).getD []).reverse.any
    (fun b => !State.blockerDischargedH (hashSetOf loaded.state.presentIssues)
      (hashAssoc loaded.state.effStatusAll.toList) loaded.state b)) = _
  simp only [State.blocksByTarget_eq, State.blockerDischargedH_eq]
  rfl

/-! ## Edges, canonical parent, labels, meta

The canonical display parent is proved kernel-side (`Tl.Kernel.CanonParent`,
ADR-0003 §4): the spec is `State.canonicalParent`, and the selection core
`State.canonParentSelect` is shared with the production accessor below, so there
is no shell twin of the pick. -/

/-- The greatest live tag of an edge via the hoisted hashes equals the kernel
    spec `maxLiveTag` — the two `Edge`-keyed probes discharge the tag/tombstone
    lookups, then the fold is the same `State.maxLiveFold`. -/
theorem View.maxTag_eq (v : View) (e : Edge)
    (hadds : v.idx.edgeTags = Tl.Kernel.hashAssoc v.state.edges.adds.toList)
    (hrem : v.idx.edgeRemoved = Tl.Kernel.hashAssoc v.state.edges.removed.toList) :
    v.maxTag e = v.state.maxLiveTag e := by
  show State.maxLiveFold (v.idx.edgeTags[e]?.getD FinSet.empty)
      (v.idx.edgeRemoved[e]?.getD FinSet.empty) = _
  rw [hadds, hrem, Tl.Kernel.getElem?_hashAssoc_amap, Tl.Kernel.getElem?_hashAssoc_amap]
  rfl

/-- The production canonical parent — the shared kernel selection core
    (`State.canonParentSelect`) over the hoisted views: candidates from the
    parent-by-child bucket (vs `parentsOf` re-deriving `presentEdges`) and tags
    from the edge tag and tombstone hashes `v.maxTag` (vs O(E) `tagsOf`/`removedOf`
    finds), so the tree's `isRoot` runs it O(deg)/row, not O(E)/row. Pinned equal
    to the spec `State.canonicalParent` for a present child (`canonicalParentE_eq`). -/
def canonicalParentE (v : View) (i : IssueId) : Option IssueId :=
  State.canonParentSelect (fun p => v.maxTag (p, i, EdgeKind.Parent)) (v.parents i)

/-- `(l.filter p).map f` as a `filterMap` — the fusion the parent-bucket bridge
    below reads `parentsOf` through. -/
private theorem map_filter_eq_filterMap {α β : Type _} (p : α → Bool) (f : α → β)
    (l : List α) : (l.filter p).map f = l.filterMap (fun a => if p a then some (f a) else none) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : p x = true
    · rw [List.filter_cons_of_pos h, List.map_cons, ih,
        List.filterMap_cons_some (f := fun a => if p a then some (f a) else none)
          (show (if p x then some (f x) else none) = some (f x) from ite_eq_left h)]
    · rw [List.filter_cons_of_neg h, ih,
        List.filterMap_cons_none (f := fun a => if p a then some (f a) else none)
          (show (if p x then some (f x) else none) = none from ite_eq_right h)]

/-- The parent-by-child bucket lists exactly the spec candidate parents of a
    *present* child: the bucket is over `parentEdges` (child-present filtered),
    but for a present `i` that filter is redundant, so it agrees with `parentsOf`
    (which does not filter the child). -/
theorem View.parents_eq (v : View) (i : IssueId)
    (hpbc : v.idx.pbc = Tl.Kernel.bucketBy (v.state.parentEdges.map (fun p => (p.2, p.1))))
    (hi : v.state.hasIssue i) : v.parents i = v.state.parentsOf i := by
  show (v.idx.pbc[i]?.getD []).reverse = _
  rw [hpbc, Tl.Kernel.getD_bucketBy]
  unfold State.parentEdges State.parentsOf
  rw [List.map_filterMap, List.filter_filterMap, List.map_filterMap,
    map_filter_eq_filterMap]
  apply List.filterMap_congr rfl
  intro e _
  obtain ⟨f, t, k⟩ := e
  show Option.map (fun p => p.2) (Option.filter (fun p => p.1 == i)
      (Option.map (fun p => (p.2, p.1))
        (if (decide (k = EdgeKind.Parent) && decide (v.state.hasIssue t)) = true
         then some (f, t) else none)))
    = if decide (k = EdgeKind.Parent ∧ t = i) then some f else none
  by_cases hb : (decide (k = EdgeKind.Parent) && decide (v.state.hasIssue t)) = true
  · rw [ite_eq_left hb, Option.map_some, Option.filter_some,
      apply_ite (Option.map (fun p : IssueId × IssueId => p.2)), Option.map_some, Option.map_none]
    have hk : k = EdgeKind.Parent := of_decide_eq_true (Bool.and_eq_true .. |>.mp hb).1
    by_cases ht : t = i
    · rw [ite_eq_left (show ((t, f).1 == i) = true by simp only [beq_iff_eq]; exact ht),
        ite_eq_left (decide_eq_true (show k = EdgeKind.Parent ∧ t = i from ⟨hk, ht⟩))]
    · rw [ite_eq_right (show ¬ ((t, f).1 == i) = true by simp only [beq_iff_eq]; exact ht),
        ite_eq_right (fun hc => ht (of_decide_eq_true hc).2)]
  · rw [ite_eq_right hb, Option.map_none, Option.filter_none, Option.map_none, eq_comm, ite_eq_right]
    intro hc
    obtain ⟨hck, hct⟩ := of_decide_eq_true hc
    exact hb (by rw [decide_eq_true hck, decide_eq_true (hct ▸ hi : v.state.hasIssue t), Bool.and_true])

/-- **(d)** the production canonical parent equals the kernel spec for a present
    child, given a well-formed index (its parent-by-child bucket and edge
    tag/tombstone hashes built from `v.state`). `hasIssue i` closes the
    child-present candidate-set gap (`parentEdges` filters the child, `parentsOf`
    does not); the hash hypotheses discharge the `Edge`-keyed probes. -/
theorem canonicalParentE_eq (v : View) (i : IssueId) (hi : v.state.hasIssue i)
    (hpbc : v.idx.pbc = Tl.Kernel.bucketBy (v.state.parentEdges.map (fun p => (p.2, p.1))))
    (hadds : v.idx.edgeTags = Tl.Kernel.hashAssoc v.state.edges.adds.toList)
    (hrem : v.idx.edgeRemoved = Tl.Kernel.hashAssoc v.state.edges.removed.toList) :
    canonicalParentE v i = v.state.canonicalParent i := by
  unfold canonicalParentE State.canonicalParent
  rw [View.parents_eq v i hpbc hi]
  congr 1
  funext p
  exact View.maxTag_eq v (p, i, EdgeKind.Parent) hadds hrem

theorem canonicalParentE_ofLoaded (dirs : Dirs) (loaded : Loaded) (now : Nat)
    (replica : Option Tl.Clock.Replica) (note : Option String) (i : IssueId)
    (present : loaded.state.hasIssue i)
    (prov : AMap IssueId Prov := provenanceMap loaded.ops) :
    canonicalParentE (View.ofLoaded dirs loaded now replica note prov) i = loaded.state.canonicalParent i := by
  apply canonicalParentE_eq (View.ofLoaded dirs loaded now replica note prov) i present _ rfl rfl
  change bucketBy ((State.parentEdgesFast loaded.state).map _) = _
  rw [State.parentEdgesFast_eq]
  rfl

def dependenciesJson (edges : List Edge) (i : IssueId) : Json :=
  let rows := edges.filter (fun (f, t, _) => f == i || t == i)
  Json.arr (rows.map (fun (f, t, k) =>
    Json.mkObj [("type", Json.str (edgeKindWire k)),
                ("from", Json.str (displayId f)),
                ("to", Json.str (displayId t))])).toArray

private def labelsJson (d : IssueData) : Json :=
  Json.arr (d.labels.presentElements.map (Json.str ∘ sanitizeSingle)).toArray

/-- One journal entry as its `--json` object (ADR-0027): `{id, tag, time,
    actor, text}` — `id` is the minted handle (bare, 16 chars), `tag` the
    always-unique canonical add-tag string (the collision escape hatch),
    `time` the add op's HLC physical time, `actor` the envelope actor or
    `null`. A removed placeholder (`removed := true`) swaps `text` for
    `"removed": true`. The single note-entry JSON builder — `show`, `note add`,
    and `note list` all render through it (Commands reuses it via this module),
    so the `{id,tag,time,actor,text}` shape lives in one place. -/
def noteEntryJson (st : Tl.Crdt.Stamp) (p : Tl.Crdt.NotePayload) (removed : Bool := false) :
    Json :=
  Json.mkObj ([
    ("id", Json.str (sanitizeSingle p.handle)),
    ("tag", Json.str (tagOfStamp st)),
    ("time", Json.str (hlcIso st.hlc)),
    ("actor", match p.actor with | some a => Json.str (sanitizeSingle a) | none => Json.null)]
    ++ (if removed then [("removed", Json.bool true)]
        else [("text", Json.str (sanitizeMulti p.text))]))

/-- One journal entry as a human line (ADR-0027): `[handle] time · actor`, then
    the entry text on following lines — or ` (removed)` and no text for a
    placeholder. The single note-entry human renderer — the `show` NOTES fence
    and `note list` both render through it. -/
def noteHumanLine (st : Tl.Crdt.Stamp) (p : Tl.Crdt.NotePayload) (removed : Bool := false) :
    String :=
  let who := match p.actor with | some a => s!" · {sanitizeSingle a}" | none => ""
  let head := s!"[{sanitizeSingle p.handle}] {hlcIso st.hlc}{who}"
  if removed then s!"{head} (removed)" else s!"{head}\n{sanitizeMulti p.text}"

/-- The visible journal, oldest first (stamp-ascending — the kernel order). -/
private def notesJson (d : IssueData) : Json :=
  Json.arr (d.notes.visibleEntries.map (fun (st, p) => noteEntryJson st p)).toArray

private def metaJson (d : IssueData) : Json :=
  -- Meta keys are emitted as-is (not control-stripped): the `--json` encoder
  -- escapes control bytes safely, and stripping keys would silently collapse
  -- two distinct stored keys that differ only in control chars into one
  -- mkObj member — silent data loss the loud-never-silent rule forbids
  -- (ADR-0014, amended: keys are escaped-not-stripped on the JSON path; the
  -- human path does not render meta in stage 1). Values are still sanitized.
  Json.mkObj ((AMap.keys d.metadata).filterMap (fun k =>
    match (d.metadata.find k).bind (·.value) with
    | some (some v) =>
      -- duplicate-of holds an id: render display form when well-formed (ADR-0008)
      if k == "duplicate-of" && validId v then some (k, Json.str (displayId v))
      else some (k, Json.str (sanitizeSingle v))
    | _ => none))

/-- The stored `duplicate-of` target (bare), if any. -/
def duplicateOf (s : State) (i : IssueId) : Option IssueId :=
  duplicateTarget (s.issueData i)

/-! ## The issue objects (ADR-0003/0020) -/

private def optField (k : String) (v : Option Json) : List (String × Json) :=
  match v with
  | some j => [(k, j)]
  | none => []

/-- The full issue object (`show`, mutation echoes). -/
def issueObj (v : View) (i : IssueId) : Json :=
  let d := v.issueData i
  let pr := v.provFor i
  Json.mkObj <|
    [("id", Json.str (displayId i)),
     ("status", Json.str (statusWire d.statusOf)),
     ("effectiveStatus", Json.str ((v.effStatus i).wire)),
     ("priority", jnum d.priorityOf.val),
     ("isEpic", Json.bool (v.isEpic i)),
     ("ready", Json.bool (v.ready i)),
     ("blocked", Json.bool (v.blocked i)),
     ("deferred", Json.bool (v.deferred i)),
     ("labels", labelsJson d),
     ("notes", notesJson d),
     ("meta", metaJson d),
     ("dependencies", dependenciesJson v.edges i)]
    ++ optField "title" ((d.title.value).map (Json.str ∘ sanitizeSingle))
    ++ optField "assignee" ((d.assignee.value.getD none).map (Json.str ∘ sanitizeSingle))
    ++ optField "slug" ((d.slug.value.getD none).map (Json.str ∘ sanitizeSingle))
    ++ optField "description" ((d.description.value.getD none).map (Json.str ∘ sanitizeMulti))
    ++ optField "deferUntil" ((d.deferUntilOf).map (Json.str ∘ Time.isoOfEpochMs))
    ++ optField "closeResolution"
        ((d.closeResolution.value.getD none).map (Json.str ∘ resolutionWire))
    ++ optField "parent" ((canonicalParentE v i).map (Json.str ∘ displayId))
    ++ optField "createdAt" (pr.createdAt.map (Json.str ∘ hlcIso))
    ++ optField "updatedAt" ((d.updatedAtStamp).map (fun st => Json.str (hlcIso st.hlc)))
    ++ optField "closedAt" ((statusClosedAt d).map (Json.str ∘ hlcIso))
    ++ optField "claimedAt" ((pr.claimedAt d).map (Json.str ∘ hlcIso))
    ++ [("provenance", Json.mkObj <|
          -- an `import:source` meta marks an imported issue (ADR-0005); else native
          [("source", Json.str (match (d.metadata.find "import:source").bind (·.value) with
            | some (some _) => "imported" | _ => "native")),
           ("createdBy", pr.createdBy.elim Json.null (Json.str ∘ sanitizeSingle))]
          ++ optField "replica" (pr.createdReplica.map (Json.str ∘ (toCrockford · 13))))]

/-- The trimmed list/ready row (ADR-0020): selection-driving scalars +
    derived booleans + the two graph counts. -/
def issueRow (v : View) (i : IssueId)
    (updated : Option Nat := (v.issueData i).updatedAtStamp.map (·.hlc)) : Json :=
  let d := v.issueData i
  let pr := v.provFor i
  Json.mkObj <|
    [("id", Json.str (displayId i)),
     ("status", Json.str (statusWire d.statusOf)),
     ("effectiveStatus", Json.str ((v.effStatus i).wire)),
     ("priority", jnum d.priorityOf.val),
     ("isEpic", Json.bool (v.isEpic i)),
     ("ready", Json.bool (v.ready i)),
     ("blocked", Json.bool (v.blocked i)),
     ("deferred", Json.bool (v.deferred i)),
     ("dependencyCount", jnum (v.blockers i).length),
     ("dependentCount", jnum (v.dependents i).length)]
    ++ optField "title" ((d.title.value).map (Json.str ∘ sanitizeSingle))
    ++ optField "assignee" ((d.assignee.value.getD none).map (Json.str ∘ sanitizeSingle))
    -- the wake-up time, only while actively deferred — the triage info `tl list
    -- --deferred` needs (a past `deferUntil` already resumed, so it is omitted)
    ++ optField "deferUntil"
        (if v.deferred i then (d.deferUntilOf).map (Json.str ∘ Time.isoOfEpochMs) else none)
    ++ optField "createdAt" (pr.createdAt.map (Json.str ∘ hlcIso))
    ++ optField "updatedAt" (updated.map (fun h => Json.str (hlcIso h)))

/-- One human line per issue (plain stage-1 output). -/
def issueLine (v : View) (i : IssueId) : String :=
  let d := v.issueData i
  let title := sanitizeSingle ((d.title.value).getD "(untitled)")
  -- show the wake-up time on the deferred flag (triage), not just `[deferred]`
  let deferFlag := match (if v.deferred i then d.deferUntilOf else none) with
    | some t => s!" [deferred until {Time.isoOfEpochMs t}]"
    | none => ""
  let flags := String.intercalate ""
    [if v.isEpic i then " [epic]" else "",
     if v.blocked i then " [blocked]" else "",
     deferFlag]
  s!"{displayId i}  p{d.priorityOf.val}  {(v.effStatus i).wire}  {title}{flags}"

end Tl.Cli
