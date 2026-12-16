/- Ready and list queries with their shared facets and ranking proofs. -/
import Tl.Cli.Commands.Sync
import Tl.Kernel.Ranking
import Tl.Kernel.Frame

namespace Tl.Cli

open Tl.Store
open Tl.Kernel
open Tl.Format
open Tl.Crdt
open Lean (Json)

/-- The styled one-line listing + footer (ADR-0017 §1/§3), shared by ready
    and list. `summary` is the footer's one-line; `total` drives the
    truncation disclosure. -/
private def listRender (v : View) (rows : List IssueId) (total : Nat) (summary empty : String)
    : Style → String := fun st =>
  if rows.isEmpty && total == 0 then empty
  else String.intercalate "\n" (rows.map (styledLine st v))
    ++ "\n" ++ footer st summary rows.length total

/-! ### Shared read filter facets (ADR-0020)

`ready` and `list` take the same `--label`/`--assignee` facets with the same
semantics, so the predicates and the echoed human clause live here once and
both verbs call them — the two surfaces cannot drift. -/

/-- One read filter facet (`--label`/`--deferred`/`--stale`/`--status`/
    `--assignee`/`--priority`/`--blocked`): a predicate over the sorted set,
    gated by whether the facet is even in play (`active` — an absent/empty
    flag is a no-op, not a false-matching filter), plus whether a match on it
    already licenses showing a closed/rolled-up issue. `applyFacets`/
    `facetsBypassGate` fold a `List ListFacet` in place of what used to be one
    hand-threaded `let sorted := if active then sorted.filter pred else
    sorted` reassignment per facet, plus a separately-maintained gate
    condition (`showAll || staleArg.isSome || deferred || …`) — a new facet is
    one list entry, not two edits kept in sync only by a comment. -/
structure ListFacet where
  active : Bool
  pred : IssueId → Bool
  /-- `--deferred`/`--stale`/`--status` all select *into* the closed/rolled-up
      set on purpose, so an active match there licenses standing down the
      default effClosed gate; `--label`/`--assignee`/`--priority`/`--blocked`
      only ever refine the existing open set, so they leave the gate standing
      (`false`, the default). `ready` never consults this — its set is
      workable-only by construction, so nothing there can bypass a gate. -/
  bypassClosedGate : Bool := false

/-- Every active facet's predicate, ANDed onto `sorted`. One pass per active
    facet; the result is a single conjunctive filter of the input, so neither
    the fold order nor the order of the facet list changes it
    (`applyFacets_eq_filter`, `applyFacets_of_perm`). -/
def applyFacets (facets : List ListFacet) (sorted : List IssueId) : List IssueId :=
  facets.foldl (fun acc f => if f.active then acc.filter f.pred else acc) sorted

/-- Whether any active facet in the list licenses bypassing the default
    effClosed gate. -/
def facetsBypassGate (facets : List ListFacet) : Bool :=
  facets.any (fun f => f.active && f.bypassClosedGate)

/-! #### The facet algebra, proved

The claims the read verbs make about `applyFacets` — ADR-0020's "different
facets compose with AND", the `ListFacet` docstring's "an absent/empty flag is a
no-op, not a false-matching filter", and `cmdReady`'s "filter keeps order, so
`count` stays the post-filter total and `items` the ranked head of it" — are
properties of a pure total fold, so they are theorems here rather than sampled
rows in the CLI suite (ADR-0004 tiering: prove what is provable).

All of them decompose from **one** characterization: the fold *is* a single
`List.filter` by the conjunction of every active facet's predicate
(`applyFacets_eq_filter`). Membership, order, multiplicity and the empty-flag
reading are then corollaries of that one statement rather than four independent
laws — an implementation that deduplicated its survivors would satisfy the
membership and sublist corollaries but not the characterization. (Reordering is
already ruled out by the sublist corollary, since `List.Sublist` is
order-preserving.) The cross-layer consequence follows too: no facet can widen
`ready`'s workable set.

The CLI suite keeps its facet rows, but as a regression net over the compiled
code and the flag wiring (`cliReadyFacetTests` / `cliListFacetComposeTests`
through the binary, `readyRankedTests` in-process), never as the evidence for
the algebra. -/

theorem applyFacets_nil (sorted : List IssueId) : applyFacets [] sorted = sorted := rfl

theorem applyFacets_cons (f : ListFacet) (facets : List ListFacet) (sorted : List IssueId) :
    applyFacets (f :: facets) sorted
      = applyFacets facets (if f.active then sorted.filter f.pred else sorted) := rfl

/-- **The characterization.** The fold is exactly one `List.filter` by the
    conjunction of every *active* facet's predicate — an inactive facet
    contributes the `true` clause. Everything else about `applyFacets` (which
    elements survive, in which order, how many copies of each, and what an
    absent flag does) is a corollary of this single equation, so no
    reimplementation that changes any of those can satisfy it. -/
theorem applyFacets_eq_filter (facets : List ListFacet) (sorted : List IssueId) :
    applyFacets facets sorted
      = sorted.filter (fun i => facets.all (fun f => !f.active || f.pred i)) := by
  induction facets generalizing sorted with
  | nil => exact (List.filter_true sorted).symm
  | cons f fs ih =>
    rw [applyFacets_cons]
    cases hf : f.active with
    | true =>
      rw [ite_eq_left rfl, ih, List.filter_filter]
      refine List.filter_congr (fun x _ => ?_)
      rw [List.all_cons, hf]
      simp only [Bool.not_true, Bool.false_or]
      exact Bool.and_comm _ _
    | false =>
      rw [ite_eq_right Bool.false_ne_true, ih]
      refine List.filter_congr (fun x _ => ?_)
      rw [List.all_cons, hf]
      simp only [Bool.not_false, Bool.true_or, Bool.true_and]

/-- **AND-composition, and no-op inactivity.** Membership after the fold is
    membership before it conjoined with every *active* facet's predicate: the
    facets compose with AND regardless of order, and an inactive facet
    contributes nothing (rather than filtering everything out). -/
theorem mem_applyFacets_iff (facets : List ListFacet) (sorted : List IssueId) (i : IssueId) :
    i ∈ applyFacets facets sorted
      ↔ i ∈ sorted ∧ ∀ f ∈ facets, f.active = true → f.pred i = true := by
  rw [applyFacets_eq_filter, List.mem_filter]
  constructor
  · intro h
    refine ⟨h.1, fun f hf hact => ?_⟩
    have hfa : (!f.active || f.pred i) = true := List.all_eq_true.mp h.2 f hf
    rw [hact] at hfa
    simp only [Bool.not_true, Bool.false_or] at hfa
    exact hfa
  · intro h
    refine ⟨h.1, List.all_eq_true.mpr (fun f hf => ?_)⟩
    cases hact : f.active with
    | false => simp only [Bool.not_false, Bool.true_or]
    | true =>
      simp only [Bool.not_true, Bool.false_or]
      exact h.2 f hf hact

/-- **The no-op reading, at list-identity strength.** `mem_applyFacets_iff`
    settles membership; this settles the list. When no facet is in play the
    fold returns its input *unchanged* — an absent or empty flag cannot even
    reorder or deduplicate the set, let alone filter it to nothing. -/
theorem applyFacets_eq_self_of_inactive (facets : List ListFacet) (sorted : List IssueId)
    (h : ∀ f ∈ facets, f.active = false) : applyFacets facets sorted = sorted := by
  rw [applyFacets_eq_filter, List.filter_congr (q := fun _ => true)
    (fun x _ => List.all_eq_true.mpr (fun f hf => by rw [h f hf]; rfl))]
  exact List.filter_true sorted

/-- **The facet list is a set, not a pipeline.** Reordering the facets — which
    predicate the fold runs first — cannot change the result, because the result
    is the conjunctive filter of all of them. -/
theorem applyFacets_of_perm {facets facets' : List ListFacet} (h : facets.Perm facets')
    (sorted : List IssueId) : applyFacets facets sorted = applyFacets facets' sorted := by
  rw [applyFacets_eq_filter, applyFacets_eq_filter]
  refine List.filter_congr (fun x _ => ?_)
  cases hg : facets'.all (fun f => !f.active || f.pred x) with
  | true => exact List.all_eq_true.mpr (fun f hf => List.all_eq_true.mp hg f (h.mem_iff.mp hf))
  | false =>
    obtain ⟨f, hf, hpf⟩ := List.all_eq_false.mp hg
    cases hfs : facets.all (fun f => !f.active || f.pred x) with
    | false => rfl
    | true => exact absurd (List.all_eq_true.mp hfs f (h.mem_iff.mpr hf)) hpf

/-- **Order and multiplicity preservation.** The filtered list is a sublist of
    the input: facets remove elements, and change nothing else — not the order
    of the survivors, and not how many copies of each survive (a `filter` keeps
    every copy that passes; `applyFacets_eq_filter` is what rules out a
    deduplicating fold, which this sublist law alone would permit). This is what
    makes a read verb's post-filter list still the *ranked* list — `cmdReady`
    reports `ranked.length` as the total and renders `readyPage ranked limit`
    from it, both of which need the ranking to survive the fold. -/
theorem applyFacets_sublist (facets : List ListFacet) (sorted : List IssueId) :
    (applyFacets facets sorted).Sublist sorted := by
  rw [applyFacets_eq_filter]
  exact List.filter_sublist

/-- The closed-gate bypass is exactly "some active facet selects into the closed
    set" — the condition `cmdList` stands the default effClosed gate down on. An
    inactive facet cannot license it, so an unused `--status`/`--stale`/
    `--deferred` flag never widens the default open-set view. -/
theorem facetsBypassGate_eq_true_iff (facets : List ListFacet) :
    facetsBypassGate facets = true
      ↔ ∃ f ∈ facets, f.active = true ∧ f.bypassClosedGate = true := by
  simp only [facetsBypassGate, List.any_eq_true, Bool.and_eq_true]

/-- **`ready`'s post-facet queue.** The proved workable set for a view, narrowed
    by the read facets — the one expression `cmdReady` reports `count` and
    `items` from. It is a named production definition rather than an inline
    `let` so that the laws below are stated about the code that runs: an edit to
    the *derivation* — a different rollup, another queue, an extra filter — is an
    edit to this definition and breaks the theorems instead of quietly orphaning
    them. What it does not mechanize is `cmdReady` continuing to call it; that
    much stays a review obligation. -/
def readyRanked (v : View) (facets : List ListFacet) : List IssueId :=
  applyFacets facets (State.readyFast v.rollup v.state v.now)

/-- **The queue, characterized at the production expression.** The narrowing
    laws below are one-directional by design, and on their own a `readyRanked`
    that returned `[]` would satisfy every one of them — under-reporting is the
    failure a queue verb's users actually suffer. This is the iff that rules it
    out: a row is in `ready`'s output exactly when the kernel calls it ready and
    every supplied facet accepts it. `readyRanked_cannot_widen` is its forward
    half. -/
theorem mem_readyRanked_iff (v : View) (facets : List ListFacet) (i : IssueId)
    (hv : v.rollup = v.state.effStatusAll) :
    i ∈ readyRanked v facets
      ↔ i ∈ v.state.ready v.now ∧ ∀ f ∈ facets, f.active = true → f.pred i = true := by
  rw [readyRanked, mem_applyFacets_iff, hv, State.readyFast_eq]

/-- …with the rollup hypothesis discharged at production's only view
    constructor, so nothing is assumed about the view beyond how it was built. -/
theorem mem_readyRanked_ofLoaded_iff (facets : List ListFacet) (i : IssueId)
    (dirs : Dirs) (loaded : Loaded) (now : Nat) (replica : Option Tl.Clock.Replica)
    (refreshNote : Option String) (prov : AMap IssueId Prov := provenanceMap loaded.ops) :
    i ∈ readyRanked (View.ofLoaded dirs loaded now replica refreshNote prov) facets
      ↔ i ∈ (View.ofLoaded dirs loaded now replica refreshNote prov).state.ready now
        ∧ ∀ f ∈ facets, f.active = true → f.pred i = true :=
  mem_readyRanked_iff _ facets i (View.rollup_ofLoaded dirs loaded now replica refreshNote prov)

/-- **No facet can widen `ready`.** `cmdReady` folds its facets over the fast
    workable queue; every survivor is still in the proved `ready` set. Composes
    the AND-law above (a facet only ever removes) with the kernel's refinement
    bridge `State.readyFast_eq`; `hrollup` is `View.ofLoaded`'s construction of
    `v.rollup` (`= v.state.effStatusAll`). -/
theorem readyFacets_cannot_widen (facets : List ListFacet) (rollup : AMap IssueId Status)
    (s : State) (now : Instant) (i : IssueId) (hrollup : rollup = s.effStatusAll)
    (h : i ∈ applyFacets facets (State.readyFast rollup s now)) : i ∈ s.ready now := by
  subst hrollup
  rw [← State.readyFast_eq s now]
  exact ((mem_applyFacets_iff facets _ i).mp h).1

/-- The same bound read through `mem_ready_iff`: a facet survivor is a
    materialized issue satisfying the full readiness predicate (open, non-epic,
    non-deferred, every blocker discharged). A filtered `tl ready` row is never
    a row `tl ready` could not have shown unfiltered. -/
theorem readyFacets_isReady (facets : List ListFacet) (rollup : AMap IssueId Status)
    (s : State) (now : Instant) (i : IssueId) (hrollup : rollup = s.effStatusAll)
    (h : i ∈ applyFacets facets (State.readyFast rollup s now)) :
    i ∈ s.presentIssues ∧ s.isReady now i = true :=
  (mem_ready_iff s now i).mp (readyFacets_cannot_widen facets rollup s now i hrollup h)

/-- **The ranking survives the facets.** A sublist of a sorted list is sorted, so
    the filtered queue is still ordered by the kernel's `readyLe` ranking — the
    step `cmdReady`'s "still the ranked list" comment needs and that
    `applyFacets_sublist` alone does not give. `readyPage_sorted` carries it
    through the `--limit` cap, so the rendered head is the top of that
    ranking. -/
theorem readyFacets_sorted (facets : List ListFacet) (rollup : AMap IssueId Status)
    (s : State) (now : Instant) (hrollup : rollup = s.effStatusAll) :
    List.Pairwise (fun a b => s.readyLe a b = true)
      (applyFacets facets (State.readyFast rollup s now)) := by
  subst hrollup
  have hsub : (applyFacets facets (State.readyFast s.effStatusAll s now)).Sublist (s.ready now) :=
    (State.readyFast_eq s now) ▸ applyFacets_sublist facets (State.readyFast s.effStatusAll s now)
  exact List.Pairwise.sublist hsub (State.ready_sorted s now)

/-- The bound at the production expression: every row `cmdReady` can report is a
    row of the proved `ready` set. `hv` is the view-construction invariant
    (`View.rollup_ofLoaded`), discharged in `readyRanked_cannot_widen_ofLoaded`. -/
theorem readyRanked_cannot_widen (v : View) (facets : List ListFacet) (i : IssueId)
    (hv : v.rollup = v.state.effStatusAll) (h : i ∈ readyRanked v facets) :
    i ∈ v.state.ready v.now :=
  readyFacets_cannot_widen facets v.rollup v.state v.now i hv h

/-- …with the hypothesis discharged at production's only view construction: a
    full or cached listing carries the
    batched rollup of its own state, so a facet survivor is a genuine `ready`
    row with nothing assumed about the view beyond how it was built. -/
theorem readyRanked_cannot_widen_ofLoaded (facets : List ListFacet) (i : IssueId)
    (dirs : Dirs) (loaded : Loaded) (now : Nat) (replica : Option Tl.Clock.Replica)
    (refreshNote : Option String) (prov : AMap IssueId Prov := provenanceMap loaded.ops)
    (h : i ∈ readyRanked (View.ofLoaded dirs loaded now replica refreshNote prov) facets) :
    i ∈ (View.ofLoaded dirs loaded now replica refreshNote prov).state.ready now :=
  readyRanked_cannot_widen _ facets i
    (View.rollup_ofLoaded dirs loaded now replica refreshNote prov) h

/-- Half of `cmdReady`'s `count`/`items` discipline, at the production
    expression: the reported list is a subsequence of the workable queue, so
    `ranked.length` is the post-filter total of that queue and never more. The
    `items` half belongs to `readyPage_prefix` below, which is stated about the
    cap `cmdReady` actually renders through. -/
theorem readyRanked_sublist (v : View) (facets : List ListFacet) :
    (readyRanked v facets).Sublist (State.readyFast v.rollup v.state v.now) :=
  applyFacets_sublist facets _

/-- …and it is still ranked. -/
theorem readyRanked_sorted (v : View) (facets : List ListFacet)
    (hv : v.rollup = v.state.effStatusAll) :
    List.Pairwise (fun a b => v.state.readyLe a b = true) (readyRanked v facets) :=
  readyFacets_sorted facets v.rollup v.state v.now hv

/-- **`ready`'s rendered page.** `--limit` applied to the ranked queue, with `0`
    meaning uncapped (ADR-0020). Named for the reason `readyRanked` is: the cap
    is the last step between the proved queue and what the user sees, so it
    belongs inside the perimeter rather than living as an anonymous `let` that
    the prefix law only resembles. It takes the already-computed queue rather
    than rebuilding it, so naming it costs no second fold. -/
def readyPage (ranked : List α) (limit : Nat) : List α :=
  if limit == 0 then ranked else ranked.take limit

/-- The page is a prefix of the queue — including the uncapped `--limit 0`
    branch, which the bare `take` law does not reach. With `readyPage_length`
    that is exactly "uncapped, or the first `limit` rows"; on its own the prefix
    law would also admit an empty page. -/
theorem readyPage_prefix (ranked : List IssueId) (limit : Nat) :
    (readyPage ranked limit).IsPrefix ranked := by
  unfold readyPage
  by_cases h : (limit == 0) = true
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    exact List.take_prefix limit ranked

/-- **The page is as long as the cap allows.** With `readyPage_prefix` this is
    exactly "uncapped, or the first `limit` rows": a prefix is pinned by its
    length. Each half rules out a degenerate page the other permits — an empty
    page satisfies the prefix law, and the *bottom* `limit` rows satisfy this
    one — so both are load-bearing and neither landmark may be retired alone. -/
theorem readyPage_length (ranked : List IssueId) (limit : Nat) :
    (readyPage ranked limit).length
      = if limit == 0 then ranked.length else min limit ranked.length := by
  unfold readyPage
  by_cases h : (limit == 0) = true
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    exact List.length_take

/-- The cap cannot introduce a row: every row `cmdReady` renders is still in the
    proved `ready` set, at the exact expression it renders from. -/
theorem mem_readyPage_ready (v : View) (facets : List ListFacet) (limit : Nat) (i : IssueId)
    (hv : v.rollup = v.state.effStatusAll)
    (h : i ∈ readyPage (readyRanked v facets) limit) : i ∈ v.state.ready v.now :=
  readyRanked_cannot_widen v facets i hv
    ((readyPage_prefix (readyRanked v facets) limit).sublist.subset h)

/-- …and the page is still ranked. -/
theorem readyPage_sorted (v : View) (facets : List ListFacet) (limit : Nat)
    (hv : v.rollup = v.state.effStatusAll) :
    List.Pairwise (fun a b => v.state.readyLe a b = true)
      (readyPage (readyRanked v facets) limit) :=
  List.Pairwise.sublist (readyPage_prefix (readyRanked v facets) limit).sublist
    (readyRanked_sorted v facets hv)

/-- `--label` (repeatable ⇒ **AND**, exact membership: an issue can carry many
    labels — ADR-0020). Shared by `ready` and `list`. -/
def labelFacet (v : View) (labels : List String) : ListFacet :=
  { active := !labels.isEmpty
    pred := fun i => labels.all (v.issueData i).labels.presentElements.contains }

/-- `--assignee` (repeatable ⇒ **OR**, exact/case-sensitive: an identity is
    discrete, not free text, and an issue holds one — ADR-0020). `targets` are
    the already-`me`-resolved names. Shared by `ready` and `list`. -/
def assigneeFacet (v : View) (targets : List String) : ListFacet :=
  { active := !targets.isEmpty
    pred := fun i => match (v.issueData i).assignee.value.getD none with
      | some a => targets.contains a
      | none => false }

/-! #### The two shared facets, proved

`mem_applyFacets_iff` fixes how facets compose *with each other* (AND). The
other half of ADR-0020's composition rule is how a *repeated* facet composes
with itself — AND for `--label` (an issue carries many labels), OR for
`--assignee` (an issue holds one) — together with the reading of an absent
flag. Both are properties of these two predicates, so they are theorems here. -/

/-- **`--label` repeats are AND.** An issue passes iff it carries *every*
    requested label; the membership test is exact (the present-element view of
    its label OR-Set), never a prefix or substring match. -/
theorem labelFacet_pred_eq_true_iff (v : View) (labels : List String) (i : IssueId) :
    (labelFacet v labels).pred i = true
      ↔ ∀ l ∈ labels, (v.issueData i).labels.presentElements.contains l = true := by
  simp only [labelFacet, List.all_eq_true]

/-- **`--assignee` repeats are OR.** An issue passes iff it *has* an assignee
    and that one value is among the (already-`me`-resolved) targets. -/
theorem assigneeFacet_pred_eq_true_iff (v : View) (targets : List String) (i : IssueId) :
    (assigneeFacet v targets).pred i = true
      ↔ ∃ a, (v.issueData i).assignee.value.getD none = some a ∧ targets.contains a = true := by
  simp only [assigneeFacet]
  cases ha : (v.issueData i).assignee.value.getD none with
  | none =>
    constructor
    · intro hc; exact Bool.noConfusion hc
    · intro hc
      obtain ⟨a, hsome, _⟩ := hc
      exact (Option.some_ne_none a hsome.symm).elim
  | some a =>
    constructor
    · intro hc; exact ⟨a, rfl, hc⟩
    · intro hc
      obtain ⟨b, hsome, hb⟩ := hc
      rw [Option.some.injEq] at hsome
      subst hsome
      exact hb

/-- An *unassigned* issue is never a `--assignee` match — the facet selects
    into the assigned set, so it can only ever narrow. -/
theorem assigneeFacet_pred_unassigned (v : View) (targets : List String) (i : IssueId)
    (h : (v.issueData i).assignee.value.getD none = none) :
    (assigneeFacet v targets).pred i = false := by
  simp only [assigneeFacet, h]

/-- **A flag is in play exactly when it was supplied.** The `→` direction is
    what makes an absent flag a no-op (by `mem_applyFacets_iff` /
    `applyFacets_eq_self_of_inactive`) rather than a filter that matches
    nothing; the `←` direction is its dual, and the one that rules out the
    opposite defect — a supplied `--label`/`--assignee` that is silently
    ignored would pass every narrowing law here, since a facet that never runs
    can never widen anything either. -/
theorem labelFacet_active_iff (v : View) (labels : List String) :
    (labelFacet v labels).active = true ↔ labels ≠ [] := by
  cases labels with
  | nil =>
    constructor
    · intro h; exact absurd h Bool.false_ne_true
    · intro h; exact absurd rfl h
  | cons l ls =>
    constructor
    · intro _; exact List.cons_ne_nil l ls
    · intro _; rfl

theorem assigneeFacet_active_iff (v : View) (targets : List String) :
    (assigneeFacet v targets).active = true ↔ targets ≠ [] := by
  cases targets with
  | nil =>
    constructor
    · intro h; exact absurd h Bool.false_ne_true
    · intro h; exact absurd rfl h
  | cons t ts =>
    constructor
    · intro _; exact List.cons_ne_nil t ts
    · intro _; rfl

theorem labelFacet_nil_inactive (v : View) : (labelFacet v []).active = false := rfl

theorem assigneeFacet_nil_inactive (v : View) : (assigneeFacet v []).active = false := rfl

/-- **The two shared facets, composed — `ready`'s facet list.** A survivor was
    in the input, carries *every* requested label, and — when `--assignee` was
    actually supplied — holds one of the requested assignees. Both flags absent
    leaves the right-hand side vacuous, which is the no-op reading; either flag
    supplied makes its clause a real obligation (via the `active` iffs above),
    which is the "a supplied flag filters" reading.

    Scope note: this is the pair `cmdReady` evaluates. `cmdList` shares the same
    two facets but folds them inside a longer list with its own five, so it does
    not instantiate *this* statement; what covers `list` is `mem_applyFacets_iff`
    over that longer list, together with `labelFacet_pred_eq_true_iff` and
    `assigneeFacet_pred_eq_true_iff` for the two shared clauses. -/
theorem mem_readyFacets_iff (v : View) (labels targets : List String)
    (sorted : List IssueId) (i : IssueId) :
    i ∈ applyFacets [labelFacet v labels, assigneeFacet v targets] sorted
      ↔ i ∈ sorted
        ∧ (∀ l ∈ labels, (v.issueData i).labels.presentElements.contains l = true)
        ∧ (targets ≠ [] →
            ∃ a, (v.issueData i).assignee.value.getD none = some a
              ∧ targets.contains a = true) := by
  rw [mem_applyFacets_iff]
  constructor
  · intro h
    obtain ⟨hs, hall⟩ := h
    refine ⟨hs, ?_, ?_⟩
    · intro l hl
      by_cases hne : labels = []
      · exact absurd (hne ▸ hl) List.not_mem_nil
      · have hact : (labelFacet v labels).active = true := (labelFacet_active_iff v labels).mpr hne
        exact (labelFacet_pred_eq_true_iff v labels i).mp
          (hall (labelFacet v labels) (List.mem_cons.mpr (Or.inl rfl)) hact) l hl
    · intro hne
      have hact : (assigneeFacet v targets).active = true :=
        (assigneeFacet_active_iff v targets).mpr hne
      exact (assigneeFacet_pred_eq_true_iff v targets i).mp
        (hall (assigneeFacet v targets)
          (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))) hact)
  · intro h
    obtain ⟨hs, hlab, hasg⟩ := h
    refine ⟨hs, fun f hf hact => ?_⟩
    rcases List.mem_cons.mp hf with rfl | hf'
    · exact (labelFacet_pred_eq_true_iff v labels i).mpr hlab
    · rcases List.mem_cons.mp hf' with rfl | hf''
      · exact (assigneeFacet_pred_eq_true_iff v targets i).mpr
          (hasg ((assigneeFacet_active_iff v targets).mp hact))
      · exact absurd hf'' List.not_mem_nil

/-- `tl ready` with neither flag returns the ranked queue verbatim. -/
theorem applyFacets_readyFacets_nil (v : View) (sorted : List IssueId) :
    applyFacets [labelFacet v [], assigneeFacet v []] sorted = sorted :=
  applyFacets_eq_self_of_inactive _ sorted (by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf'
    · exact labelFacet_nil_inactive v
    · rcases List.mem_cons.mp hf' with rfl | hf''
      · exact assigneeFacet_nil_inactive v
      · exact absurd hf'' (List.not_mem_nil))

/-- Neither shared facet licenses standing down the closed gate: both refine an
    existing open set rather than selecting into the closed one. Stated per
    facet rather than about one particular list, because the consumer is
    `cmdList` — the only caller of `facetsBypassGate` — and `cmdList` folds
    these two inside a seven-facet list with its own five. With
    `facetsBypassGate_eq_true_iff` (a bypass must come from *some* facet that
    asks for one) these two lemmas are what says sharing the facets with `ready`
    cannot introduce a gate bypass into `list`'s default open-set view, whatever
    else that list holds. (`cmdReady` never consults the flag at all: its queue
    is workable-only by construction, which is `readyFacets_isReady`.) -/
theorem labelFacet_no_bypass (v : View) (labels : List String) :
    (labelFacet v labels).bypassClosedGate = false := rfl

theorem assigneeFacet_no_bypass (v : View) (targets : List String) :
    (assigneeFacet v targets).bypassClosedGate = false := rfl

/-- The corollary at `ready`'s own pair. -/
theorem readyFacets_bypassGate_false (v : View) (labels targets : List String) :
    facetsBypassGate [labelFacet v labels, assigneeFacet v targets] = false := by
  simp only [facetsBypassGate, labelFacet, assigneeFacet, List.any_cons, List.any_nil,
    Bool.and_false, Bool.or_false]

/-- `--assignee me` resolves to the ambient actor for the *filter*; the raw
    tokens (including `me`) stay for the human echo (ADR-0013/ADR-0020). -/
def resolveAssigneeTargets (assignees : List String) (meActor : Option String) : List String :=
  assignees.map (fun t => if t == "me" then meActor.getD t else t)

/-- The one representation used to echo a facet value. A raw value may be
    entirely removed by the render sanitizer while still being a legitimate,
    exact-match stored value (for example a control-only imported label or an
    explicit actor). Keep that value filterable, but render a visible placeholder
    rather than the ambiguous dangling `label ` / `assignee ` clause. -/
def facetDisplayValue (value : String) : String :=
  let shown := sanitizeSingle value
  if shown.trimAscii.isEmpty then "(empty after sanitization)" else shown

/-- The `[filtered by …]` clause appended to a read verb's human summary: a
    stable clause order, each echoed value sanitized (the values are untrusted
    free text — Tl/Cli/Sanitize.lean), and `me` echoed verbatim rather than
    resolved. Empty when no filter is active. Shared by `ready` and `list` so
    the two footers read alike.

    The assembled clause runs through `sanitizeSingle` a second time: the
    per-value pass bounds each value at 1 KiB, but a caller repeating a facet a
    few hundred times would still compose a multi-hundred-KB one-line footer, so
    the whole suffix carries the same 1 KiB bound (with the same inline
    truncation disclosure) that every other rendered field and error message
    does. The separators are plain ASCII, so re-sanitizing changes nothing else. -/
def filterSuffix (clauses : List (String × List String)) (extras : List String) : String :=
  let named := clauses.flatMap (fun (k, vs) =>
    if vs.isEmpty then [] else
      [s!"{k} {String.intercalate ", " (vs.map facetDisplayValue)}"])
  let all := named ++ extras
  if all.isEmpty then ""
  else s!" [filtered by {sanitizeSingle (String.intercalate "; " all)}]"

/- The listing cache is an exact snapshot for these two commands only.
   Keep activity stamps from the full journal before dropping large bodies.
   Filters, ranking, staleness, and rendering still run with the current clock. -/
private structure Listing where
  view : View
  updated : Std.HashMap IssueId Nat

private def Listing.row (listing : Listing) (i : IssueId) : Json :=
  issueRow listing.view i listing.updated[i]?

-- Bump the first component when the projection or its provenance rules change.
private def listingKey (segs : List SegmentData) (own : Option String) : String :=
  (Lean.toJson (2, cacheVersion, skewWindowMs, own, segs.map fun sd =>
    (sd.replicaId, sd.bytes.size, toString (ByteArray.hash sd.bytes)))).compress

private abbrev CachedProv := IssueId × Option (String × Option String) × Option String

private def listingData (data : IssueData) : IssueData :=
  { data with description := none, notes := Journal.empty, metadata := AMap.empty }

def listingState (s : State) : State :=
  { s with data := s.data.mapVal fun _ => listingData }

theorem listingState_issueData (s : State) (i : IssueId) :
    (listingState s).issueData i = listingData (s.issueData i) := by
  simp only [listingState, State.issueData, AMap.find_mapVal]
  cases s.data.find i <;> rfl

theorem listingState_effectiveStatus (s : State) (i : IssueId) :
    (listingState s).effectiveStatus i = s.effectiveStatus i := by
  refine effectiveStatus_congr (s1 := listingState s) (s2 := s) rfl rfl ?_ i
  intro j
  rw [listingState_issueData]
  rfl

theorem listingState_ready (s : State) (now : Instant) :
    (listingState s).ready now = s.ready now := by
  refine ready_congr (s1 := listingState s) (s2 := s) rfl rfl ?_ ?_ ?_ now
  all_goals
    intro j
    rw [listingState_issueData]
    rfl

private def encodeListing (key : String) (listing : Listing) : String :=
  let v := listing.view
  let state := listingState v.state
  let prov : List CachedProv := v.prov.toList.map fun (id, p) =>
    (id, p.created.map (fun (st, actor) => (tagOfStamp st, actor)), p.lastClaim.map tagOfStamp)
  let payload := (Lean.toJson (encState state, prov, listing.updated.toList)).compress
  let body := key ++ "\n" ++ toString v.now ++ "\n" ++ payload
  body ++ "\n" ++ toString (ByteArray.hash body.toUTF8)

private def decodeListing (key : String) (d : Dirs) (replica : Option Tl.Clock.Replica)
    (now : Nat) (refreshNote : Option String) (bytes : ByteArray) : Option Listing := do
  -- Reject appends and rewrites before parsing the old state or its indexes.
  let header := (key ++ "\n").toUTF8
  guard (bytes.extract 0 header.size == header)
  let [_, timestamp, payload, checksum] := (← String.fromUTF8? bytes).splitOn "\n" | none
  let body := bytes.extract 0 (bytes.size - checksum.utf8ByteSize - 1)
  guard (toString (ByteArray.hash body) == checksum)
  -- With no deferred lines, skew admission persists until the clock moves back.
  let savedAt ← timestamp.toNat?
  guard (savedAt ≤ now)
  let json ← (Json.parse payload).toOption
  let (stateJson, rows, updated) ←
    (Lean.fromJson? (α := Json × List CachedProv × List (IssueId × Nat)) json).toOption
  let state ← decState stateJson
  let entries ← rows.mapM fun (id, created, claim) => do
    let created ← created.mapM fun (tag, actor) => do
      pure (← (stampOfTag tag).toOption, actor)
    let lastClaim ← claim.mapM fun tag => (stampOfTag tag).toOption
    pure (id, { created, lastClaim : Prov })
  let prov ← AMap.ofAscList? entries
  let loaded := assemble [] state
  return { view := View.ofLoaded d loaded now replica refreshNote prov
           updated := Std.HashMap.ofList updated }

private def loadListing (dirOverride : Option String) (skipBad : Bool) : TlM Listing :=
  withReadSnapshot dirOverride fun d replica now refreshNote => do
    let own := replica.map (·.id)
    let (segs, notes) ← readSegments d
    let eligible := !skipBad && notes.isEmpty
    let key := if eligible then listingKey segs own else ""
    if eligible then
      if let .ok bytes ← (Sys.withFd d.base (d.relCache ++ ".listing") 0 Sys.readAll).toBaseIO then
        if let some listing := decodeListing key d replica now refreshNote bytes then
          return listing
    let loaded ← foldSegmentsCached d segs skipBad (some now) own true
    let view := View.ofLoaded d { loaded with warnings := notes ++ loaded.warnings } now replica refreshNote
    let updated := Std.HashMap.ofList (loaded.state.data.toList.filterMap fun (id, data) =>
      data.updatedAtStamp.map fun st => (id, st.hlc))
    let listing := { view, updated : Listing }
    if eligible && loaded.refused.isEmpty && loaded.deferred.isEmpty && loaded.warnings.isEmpty then
      let _ ← (writeListingCache d (encodeListing key listing)).run.toBaseIO
    return listing

def cmdReady (dirOverride : Option String) (limit : Nat) (skipBad : Bool) (sync : Bool)
    (labels assignees : List String) (meActor : Option String) : TlM CmdOut := do
  let d ← discover dirOverride
  -- --sync reconciles first, best-effort: a read must not fail on a remote
  -- hiccup, so a sync error degrades to a note and the (still-useful) listing.
  let syncNotes ← if sync then
      (try (do let (_, _, pn) ← performSync d; pure pn)
       catch e => pure [s!"could not reconcile with the remote ({e.message}) — showing local state; run `tl sync`"])
    else pure []
  let listing ← loadListing dirOverride skipBad
  let v := listing.view
  let notes ← cleanReadNotes v
  -- the proved workable set, then the read facets narrow it (ADR-0020: facets
  -- change membership, never the shape) — `readyRanked`, so the laws proved
  -- above are about this list and not a copy of its derivation, and
  -- `readyPage` for the cap for the same reason. Membership is characterized
  -- both ways (`mem_readyRanked_iff`): no row can fall outside the proved
  -- `ready` set, and none that belongs is dropped. The ranking survives
  -- (`readyPage_sorted`), so `count` stays the post-filter total and `items`
  -- the ranked head of it (`readyPage_prefix`). No facet here can bypass a
  -- closed gate: `readyFast` already excludes closed/rolled-up issues, so
  -- `bypassClosedGate` is moot.
  let facets : List ListFacet :=
    [ labelFacet v labels, assigneeFacet v (resolveAssigneeTargets assignees meActor) ]
  let ranked := readyRanked v facets
  let capped := readyPage ranked limit
  let suffix := filterSuffix [("label", labels), ("assignee", assignees)] []
  -- staleness advisory (ADR-0011 §2): always derived from the posture after any
  -- --sync. A successful sync makes it clean (ahead 0, lastSync now ⇒ none); a
  -- failed --sync leaves genuine staleness, so it must still surface in
  -- data.staleness (agents read the field; humans also get the degrade note).
  let advisory ← try pure (stalenessMsg (← syncPostureOf d) v.now)
    catch e => pure (some s!"could not check sync posture: {sanitizeSingle e.message}")
  let noun := if ranked.length == 1 then "issue" else "issues"
  let r : Style → String := fun st =>
    (match advisory with | some a => st.paint "33" s!"({a})" ++ "\n" | none => "")
      ++ (listRender v capped ranked.length
            s!"Ready: {ranked.length} {noun} with no active blockers{suffix}"
            (if suffix.isEmpty then "nothing is ready"
             else s!"nothing is ready{suffix}")) st
  let data := (listPayload "items" ranked.length (capped.map listing.row)).setObjVal!
                "staleness" (advisory.elim Json.null Json.str)
  return { data, human := r Style.plain, render := some r, notes := notes ++ syncNotes }

/-- A single `--priority` value: a 0–4 priority, or a `usage` error. The sole home
    of the 0–4 contract and its message — shared by `create`/`update`'s
    `priorityFlag` and `list --priority`, so the same typo teaches the same fix
    everywhere (ADR-0008: a `message` says what to do next). -/
def parsePriorityValue (v : String) : Except Tl.Error Nat :=
  match v.toNat? with
  | some n => if n ≤ 4 then .ok n
      else .error (.mk' .usage s!"--priority must be 0-4 (got '{sanitizeSingle v}')")
  | none => .error (.mk' .usage s!"--priority must be 0-4 (got '{sanitizeSingle v}')")

/-- The raw and parsed `list` facet values as one unfalsifiable pair. Construct
    this before resolving `--assignee me` or discovering/loading a project, so
    every malformed value is a `usage` error with zero actor, filesystem, or
    log I/O while human rendering retains the exact accepted spellings. -/
structure ParsedListFacets where
  private mk ::
  labels : List String
  assignees : List String
  statusArgs : List String
  priorityArgs : List String
  staleArg : Option String
  statuses : List EffectiveStatus
  priorities : List Nat
  staleWindow : Option Nat

def parseListFacets (labels assignees statuses priorities : List String)
    (staleArg : Option String) : Except Tl.Error ParsedListFacets := do
  let parsedStatuses ← statuses.mapM fun s => match EffectiveStatus.ofWire? s with
    | some st => pure st
    | none => .error (.mk' .usage
        s!"--status: '{sanitizeSingle s}' is not a status — use open, in_progress, done, or cancelled")
  let parsedPriorities ← priorities.mapM parsePriorityValue
  let staleWindow ← match staleArg with
    | none => pure none
    | some raw => match Time.parseDurationMs? raw with
      | some window => pure (some window)
      | none => .error (.mk' .usage
          s!"--stale: '{sanitizeSingle raw}' is not a valid duration — use e.g. 45m, 1h, 24h")
  return {
    labels, assignees, statusArgs := statuses, priorityArgs := priorities,
    staleArg, statuses := parsedStatuses, priorities := parsedPriorities, staleWindow }

def cmdList (dirOverride : Option String) (limit : Nat) (tree showAll skipBad : Bool)
    (deferred : Bool) (meActor : Option String) (blocked : Bool)
    (parsed : ParsedListFacets) : TlM CmdOut := do
  -- `runVerb` parsed every facet before resolving `me`; this command therefore
  -- begins its I/O only after the complete value grammar has succeeded.
  let wantStatuses := parsed.statuses
  let wantPriorities := parsed.priorities
  let staleWindow := parsed.staleWindow
  -- `--assignee me` matches the resolved current actor; other names match verbatim.
  -- The raw `assignees` (incl. `me`) are kept for the human summary.
  let assigneeTargets := resolveAssigneeTargets parsed.assignees meActor
  let listing ← loadListing dirOverride skipBad
  let v := listing.view
  let notes ← cleanReadNotes v
  -- every issue, oldest first; then by default hide effectively-closed
  -- issues (done/cancelled, incl. rolled-up epics) — `tl ready` shows
  -- workable, `tl list` shows open work, `tl list --all` shows everything
  -- (vision / ADR-0020 list-grammar decision).
  -- createdAt from the hoisted provenance map (one log pass), not s.createdAtOf
  -- (an O(N) add-tag find per issue ⇒ O(N²) over the sort). For a present issue
  -- both are the min create-tag HLC: createdAtOf is the min over add-tag HLCs,
  -- Prov.createdAt is the min-stamp create's HLC, and Stamp orders by HLC first,
  -- so they coincide (CrossTests pins it per seed). Default 0 = createdAtOf's nil.
  let createdAt := fun i => ((v.provFor i).createdAt).getD 0
  let sorted := (v.present.map (fun i => (createdAt i, i)))
    |>.mergeSort (fun a b => decide (a.1 < b.1) || (a.1 == b.1 && decide (a.2 ≤ b.2)))
    |>.map (·.2)
  -- The seven `list` facets — `--label` (repeatable ⇒ AND), `--deferred`
  -- (ADR-0010: open with a still-future `deferUntil`, the `v.deferred` derived
  -- view — the exact complement of `ready`'s defer conjunct), `--stale`
  -- (InProgress with a `claimedAt` older than the window, mirroring
  -- `doctor`/`claim --steal` via `claimStaleDeadlineMs`), `--status` (repeatable
  -- ⇒ OR over effectiveStatus — the shown column, ADR-0020), `--assignee`
  -- (repeatable ⇒ OR, exact/case-sensitive — an identity is discrete, not free
  -- text; `me` was resolved to the actor above), `--priority` (repeatable ⇒ OR,
  -- exact 0–4 — no threshold form is frozen), and `--blocked` (the derived
  -- `blocked` view — open issues with ≥1 unclosed blocker; not the inverse of
  -- `ready`, which additionally excludes epics, in-progress, and deferred
  -- items). `--deferred`/`--stale`/`--status` select *into* the closed/rolled-up
  -- set on purpose, so they bypass the effClosed gate below — `--stale` in
  -- particular must not re-hide a claim whose epic rolled up to done: that is
  -- exactly the lingering claim to surface, which `doctor`'s staleClaims (raw
  -- status, no effClosed gate) also lists, keeping the two surfaces in
  -- agreement (ADR-0013).
  let facets : List ListFacet :=
    [ labelFacet v parsed.labels,
      { active := deferred, pred := v.deferred, bypassClosedGate := true },
      { active := staleWindow.isSome, bypassClosedGate := true
        pred := fun i => match staleWindow with
          | none => false
          | some w => (v.issueData i).statusOf == .InProgress
              && match (v.provFor i).claimedAt (v.issueData i) with
                 | some h => v.now > claimStaleDeadlineMs h w
                 | none => false },
      { active := !wantStatuses.isEmpty, bypassClosedGate := true
        pred := fun i => wantStatuses.contains (v.effStatus i) },
      assigneeFacet v assigneeTargets,
      { active := !wantPriorities.isEmpty
        pred := fun i => wantPriorities.contains (v.issueData i).priorityOf.val },
      { active := blocked, pred := v.blocked } ]
  let sorted := applyFacets facets sorted
  let visible := if showAll || facetsBypassGate facets then sorted
    else sorted.filter (fun i => !v.effClosed i)
  let openN := (visible.filter (fun i => v.effStatus i == .Open)).length
  let inProg := (visible.filter (fun i => v.effStatus i == .InProgress)).length
  -- the human summary always names which filters produced the shown rows (the JSON
  -- `count` already reflects them); a stable clause order, `me` echoed verbatim. The
  -- distinctive deferred/stale headlines and the `--all` open/in-progress breakdown
  -- are preserved, with the filter clause appended to each.
  -- the values are untrusted (assignee/label are free text); sanitize every echoed
  -- token so no control/ANSI byte reaches the footer (Tl/Cli/Sanitize.lean contract)
  let filterClauses :=
    [("status", parsed.statusArgs), ("label", parsed.labels),
     ("assignee", parsed.assignees), ("priority", parsed.priorityArgs)]
  let extras := if blocked then ["blocked"] else []
  let suffix := filterSuffix filterClauses extras
  let anyFilter := !suffix.isEmpty
  -- the zero-result line names the filter too (parity with `ready`): with a
  -- typo'd facet value a bare "no issues" cannot be told apart from an empty
  -- backlog, so the empty line says which filter produced nothing. It also
  -- carries `--deferred`/`--stale`, which name themselves in the headlines
  -- below but have no headline to appear in when nothing matched.
  let emptySuffix := filterSuffix filterClauses (extras ++
    (if deferred then ["deferred"] else []) ++
    parsed.staleArg.elim [] (fun window => [s!"stale {window}"]))
  let emptyLine := if emptySuffix.isEmpty then "no issues" else s!"no issues{emptySuffix}"
  let count := visible.length
  let noun := if count == 1 then "issue" else "issues"
  let claimNoun := if count == 1 then "claim" else "claims"
  let summary :=
    if deferred then
      s!"{count} deferred {noun} (open, deferred until a future time){suffix}"
    else if parsed.staleArg.isSome then
      s!"{count} stale {claimNoun} (in progress, older than the --stale window){suffix}"
    else if showAll then s!"Total: {count} {noun} ({openN} open, {inProg} in progress){suffix}"
    else if !parsed.statusArgs.isEmpty then s!"{count} {noun}{suffix}"
    else if anyFilter then s!"{count} open {noun} ({inProg} in progress){suffix}"
    else s!"{count} open {noun} ({inProg} in progress) — --all includes closed"
  -- the --json data is the flat items array (the tree is a human browse mode
  -- only — ADR-0017 §2; a recursive JSON shape isn't pinned)
  let capped := readyPage visible limit
  -- tree (the default render; `--flat` opts into one-line rows): a forest over
  -- the visible set. Roots = a visible issue with no visible canonical parent
  -- (an orphan, a dangling/cycle parent, or a parent hidden by the filter →
  -- top level, §2); closed children are pruned unless --all.
  let r : Style → String :=
    if tree then
      -- the visible set as a hash for O(1) "is the parent visible?" — the root
      -- test runs per visible issue, so a List `contains` here would be Θ(N²)
      let visSet := Tl.Kernel.hashSetOf visible
      let isRoot (i : IssueId) : Bool := match canonicalParentE v i with
        | none => true | some p => !visSet.contains p
      let roots := visible.filter isRoot
      -- a child renders iff it is in the visible (post-filter) set — so the tree
      -- shows exactly the filtered rows the --json `count` reports. This is
      -- `!v.effClosed` for the default and always-true for `--all` (both are then
      -- `visible`), and under a facet (--label/--stale/--deferred) it correctly
      -- hides a non-matching child of a matching parent (review).
      let keep : IssueId → Bool := visSet.contains
      fun st =>
        if roots.isEmpty then (if visible.isEmpty then emptyLine else "(no top-level issues)")
        else
          -- cap the rendered ROWS (issues, top-to-bottom), not the roots: a human
          -- asked for `limit` issues, not `limit` whole subtrees (capping roots
          -- barely bit, since a few epics expand their entire subtrees). Render the
          -- forest in reading order, then take the first `limit` lines; the footer
          -- discloses how many rows are hidden (a truncated subtree's dangling
          -- `├──` together with "Showing X of Y" reads as "more below").
          let allLines := treeForest st v roots keep v.kids
          let shown := readyPage allLines limit
          String.intercalate "\n" shown
            ++ "\n" ++ footer st summary shown.length allLines.length
    else listRender v capped visible.length summary emptyLine
  return { data := listPayload "items" visible.length (capped.map listing.row)
           human := r Style.plain, render := some r, notes }

end Tl.Cli
