/- The pure local reparent decision and its wire operations. -/
import Tl.Format.Codec
import Tl.Kernel.CanonParent
import Tl.Kernel.Apply

namespace Tl.Cli

open Tl.Crdt Tl.Kernel Tl.Format

structure ReparentPlan where
  child : IssueId
  parent : IssueId
  drop : List Edge
  add : Option Edge

private def replaces (child parent : IssueId) (edge : Edge) : Bool :=
  decide (edge.2.2 = EdgeKind.Parent ∧ edge.2.1 = child ∧ edge.1 ≠ parent)

def ReparentPlan.ofState (s : State) (child parent : IssueId) : ReparentPlan :=
  let target : Edge := (parent, child, .Parent)
  { child, parent
    drop := s.presentEdges.filter (replaces child parent)
    add := if s.edges.Present target then none else some target }

private def observedRemove (s : State) (edge : Edge) : WireOp :=
  .depRemove edge (s.edges.tagsOf edge)

def ReparentPlan.ops (plan : ReparentPlan) (s : State) : List WireOp :=
  plan.drop.map (observedRemove s) ++ plan.add.toList.map WireOp.depAdd

def ReparentPlan.isNoop (plan : ReparentPlan) : Bool :=
  plan.drop.isEmpty && plan.add.isNone

private theorem removedOf_observedRemove (original current : State) (edge point : Edge)
    (stamp : Stamp) :
    (apply current ((observedRemove original edge).toOp stamp)).edges.removedOf point =
      if point = edge then FinSet.union (current.edges.removedOf point) (original.edges.tagsOf point)
      else current.edges.removedOf point := by
  change (OrSet.merge current.edges (OrSet.tombstonesAt edge (original.edges.tagsOf edge))).removedOf point = _
  rw [OrSet.removedOf_merge]
  by_cases eq : point = edge
  · subst point
    rw [OrSet.removedOf_tombstonesAt_self, ite_eq_left rfl]
  · rw [ite_eq_right eq]
    have miss : (OrSet.tombstonesAt edge (original.edges.tagsOf edge)).removedOf point =
        FinSet.empty := by
      unfold OrSet.removedOf OrSet.tombstonesAt
      rw [AMap.find_singleton, ite_eq_right eq]
      rfl
    rw [miss, FinSet.union_empty_right]

private theorem foldRemoves (original current : State) (drop : List Edge) (point : Edge)
    (stamp : Stamp) :
    let after := (drop.map (observedRemove original)).foldl
      (fun state op => apply state (op.toOp stamp)) current
    after.edges.tagsOf point = current.edges.tagsOf point ∧
      after.edges.removedOf point =
        if point ∈ drop then FinSet.union (current.edges.removedOf point) (original.edges.tagsOf point)
        else current.edges.removedOf point := by
  induction drop generalizing current with
  | nil => exact ⟨rfl, rfl⟩
  | cons edge drop ih =>
    let next := apply current ((observedRemove original edge).toOp stamp)
    obtain ⟨tags, removed⟩ := ih next
    have nextTags : next.edges.tagsOf point = current.edges.tagsOf point := by
      change (OrSet.merge current.edges (OrSet.tombstonesAt edge (original.edges.tagsOf edge))).tagsOf point = _
      rw [OrSet.tagsOf_merge, OrSet.tagsOf_tombstonesAt, FinSet.union_empty_right]
    simp only [List.map_cons, List.foldl_cons]
    refine ⟨tags.trans nextTags, ?_⟩
    change _ = if point ∈ edge :: drop then _ else _
    rw [removed, removedOf_observedRemove]
    by_cases inTail : point ∈ drop
    · rw [ite_eq_left inTail, ite_eq_left (List.mem_cons.mpr (Or.inr inTail))]
      split
      · rw [FinSet.union_assoc, FinSet.union_idem]
      · rfl
    · rw [ite_eq_right inTail]
      by_cases eq : point = edge
      · rw [ite_eq_left eq, ite_eq_left (List.mem_cons.mpr (Or.inl eq))]
      · rw [ite_eq_right eq, ite_eq_right (fun h => (List.mem_cons.mp h).elim eq inTail)]

private theorem member_drop (s : State) (child parent : IssueId) (edge : Edge) :
    edge ∈ (ReparentPlan.ofState s child parent).drop ↔
      s.edges.Present edge ∧ edge.2.2 = EdgeKind.Parent ∧ edge.2.1 = child ∧ edge.1 ≠ parent := by
  change edge ∈ s.presentEdges.filter (replaces child parent) ↔ _
  rw [List.mem_filter, State.presentEdges, OrSet.mem_presentElements, replaces, decide_eq_true_eq]

private theorem present_after_removes (s : State) (drop : List Edge) (edge : Edge) (stamp : Stamp) :
    let after := (drop.map (observedRemove s)).foldl (fun state op => apply state (op.toOp stamp)) s
    after.edges.Present edge ↔ s.edges.Present edge ∧ edge ∉ drop := by
  obtain ⟨tags, removed⟩ := foldRemoves s s drop edge stamp
  simp only [OrSet.present_iff_exists_live_tag, tags, removed]
  by_cases inDrop : edge ∈ drop
  · rw [ite_eq_left inDrop]
    constructor
    · rintro ⟨tag, htag, live⟩
      exact (live ((FinSet.mem_union ..).mpr (Or.inr htag))).elim
    · exact fun h => (h.2 inDrop).elim
  · rw [ite_eq_right inDrop]
    exact ⟨fun h => ⟨h, inDrop⟩, And.left⟩

private theorem present_after_add_other (s : State) (target edge : Edge) (stamp : Stamp)
    (different : edge ≠ target) :
    (apply s (.edgeAdd target stamp)).edges.Present edge ↔ s.edges.Present edge := by
  have miss : (OrSet.singletonAdd target stamp).tagsOf edge = FinSet.empty := by
    unfold OrSet.tagsOf OrSet.singletonAdd
    rw [AMap.find_singleton, ite_eq_right different]
    rfl
  change (OrSet.merge s.edges (OrSet.singletonAdd target stamp)).Present edge ↔ _
  simp only [OrSet.present_iff_exists_live_tag, OrSet.tagsOf_merge, miss, OrSet.removedOf_merge,
    OrSet.removedOf_singletonAdd, FinSet.union_empty_right]

private theorem present_after_add (s : State) (target : Edge) (stamp : Stamp)
    (fresh : stamp ∉ s.edges.removedOf target) :
    (apply s (.edgeAdd target stamp)).edges.Present target := by
  change (OrSet.merge s.edges (OrSet.singletonAdd target stamp)).Present target
  apply (OrSet.present_iff_exists_live_tag ..).mpr
  rw [OrSet.tagsOf_merge, OrSet.tagsOf_singletonAdd_self, OrSet.removedOf_merge,
    OrSet.removedOf_singletonAdd, FinSet.union_empty_right]
  exact ⟨stamp, (FinSet.mem_union ..).mpr (Or.inr ((FinSet.mem_singleton ..).mpr rfl)), fresh⟩

set_option maxHeartbeats 1500000 in
/-- Folding the actual wire plan gives the requested parent and removes every
    competing parent of that child. Every other edge keeps its original
    presence. Only the optional add uses a stamp; its tag must be fresh. -/
theorem ReparentPlan.ops_effect (s : State) (child parent : IssueId) (stamp : Stamp)
    (fresh : stamp ∉ s.edges.removedOf (parent, child, .Parent)) (edge : Edge) :
    let plan := ReparentPlan.ofState s child parent
    let after := (plan.ops s).foldl (fun state op => apply state (op.toOp stamp)) s
    after.edges.Present edge ↔
      edge = (parent, child, .Parent) ∨
        (s.edges.Present edge ∧ (edge.2.2 ≠ EdgeKind.Parent ∨ edge.2.1 ≠ child)) := by
  let target : Edge := (parent, child, .Parent)
  let plan := ReparentPlan.ofState s child parent
  let mid := (plan.drop.map (observedRemove s)).foldl (fun state op => apply state (op.toOp stamp)) s
  have targetNotDropped : target ∉ plan.drop := fun h => ((member_drop s child parent target).mp h).2.2.2 rfl
  have frame := present_after_removes s plan.drop edge stamp
  have unchanged (different : edge ≠ target) :
      mid.edges.Present edge ↔
        s.edges.Present edge ∧ (edge.2.2 ≠ EdgeKind.Parent ∨ edge.2.1 ≠ child) := by
    change mid.edges.Present edge ↔ s.edges.Present edge ∧ edge ∉ plan.drop at frame
    rw [frame]
    constructor
    · rintro ⟨present, kept⟩
      refine ⟨present, ?_⟩
      by_cases kind : edge.2.2 = EdgeKind.Parent
      · right
        intro endpoint
        apply kept
        apply (member_drop s child parent edge).mpr
        refine ⟨present, kind, endpoint, ?_⟩
        intro source
        exact different (Prod.ext source (Prod.ext endpoint kind))
      · exact Or.inl kind
    · rintro ⟨present, kind | endpoint⟩
      · exact ⟨present, fun h => kind ((member_drop s child parent edge).mp h).2.1⟩
      · exact ⟨present, fun h => endpoint ((member_drop s child parent edge).mp h).2.2.1⟩
  change ((plan.ops s).foldl (fun state op => apply state (op.toOp stamp)) s).edges.Present edge ↔ _
  rw [ReparentPlan.ops, List.foldl_append]
  change ((plan.add.toList.map WireOp.depAdd).foldl
    (fun state op => apply state (op.toOp stamp)) mid).edges.Present edge ↔ _
  by_cases already : s.edges.Present target
  · have addNone : plan.add = none := ite_eq_left already
    rw [addNone]
    change mid.edges.Present edge ↔ _
    by_cases eq : edge = target
    · subst edge
      exact ⟨fun _ => Or.inl rfl, fun _ =>
        (present_after_removes s plan.drop target stamp).mpr ⟨already, targetNotDropped⟩⟩
    · rw [or_iff_right eq]
      exact unchanged eq
  · have addSome : plan.add = some target := ite_eq_right already
    rw [addSome]
    change (apply mid (.edgeAdd target stamp)).edges.Present edge ↔ _
    by_cases eq : edge = target
    · subst edge
      have removed := (foldRemoves s s plan.drop target stamp).2
      change mid.edges.removedOf target =
        (if target ∈ plan.drop then _ else _) at removed
      rw [ite_eq_right targetNotDropped] at removed
      exact ⟨fun _ => Or.inl rfl, fun _ => present_after_add mid target stamp (removed ▸ fresh)⟩
    · rw [or_iff_right eq, present_after_add_other mid target edge stamp eq]
      exact unchanged eq

/-- The CLI's no-op decision agrees with the wire plan. -/
theorem ReparentPlan.isNoop_iff_ops_eq_nil (plan : ReparentPlan) (s : State) :
    plan.isNoop = true ↔ plan.ops s = [] := by
  simp only [isNoop, ops, Bool.and_eq_true, List.isEmpty_iff, List.append_eq_nil_iff,
    List.map_eq_nil_iff]
  cases plan.add with
  | none => simp only [Option.toList, Option.isNone]
  | some edge => simp only [Option.toList, Option.isNone, Bool.false_eq_true, List.cons_ne_nil]

/-- Reparenting plans no writes exactly when the requested parent is already
    present and there are no other candidate parents for the child. -/
theorem ReparentPlan.ops_eq_nil_iff (s : State) (child parent : IssueId) :
    (ReparentPlan.ofState s child parent).ops s = [] ↔
      parent ∈ s.parentsOf child ∧ ∀ p ∈ s.parentsOf child, p = parent := by
  let plan := ReparentPlan.ofState s child parent
  let target : Edge := (parent, child, .Parent)
  rw [← isNoop_iff_ops_eq_nil, isNoop, Bool.and_eq_true, List.isEmpty_iff, and_comm]
  have hasParent : s.edges.Present target ↔ parent ∈ s.parentsOf child := by
    rw [State.mem_parentsOf, State.presentEdges, OrSet.mem_presentElements]
  have hasOthers : plan.drop = [] ↔ ∀ p ∈ s.parentsOf child, p = parent := by
    rw [List.eq_nil_iff_forall_not_mem]
    constructor
    · intro noDrop p candidate
      apply Classical.byContradiction
      intro other
      exact noDrop (p, child, .Parent) ((member_drop s child parent _).mpr
        ⟨State.present_of_mem_parentsOf s candidate, rfl, rfl, other⟩)
    · intro sole edge drop
      obtain ⟨present, kind, endpoint, other⟩ := (member_drop s child parent edge).mp drop
      obtain ⟨p, c, k⟩ := edge
      change k = EdgeKind.Parent at kind
      change c = child at endpoint
      subst k
      subst c
      exact other (sole p ((State.mem_parentsOf s child p).mpr
        ((OrSet.mem_presentElements s.edges _).mpr present)))
  rw [hasOthers, ← hasParent]
  change ((if s.edges.Present target then none else some target).isNone = true) ∧ _ ↔ _
  by_cases present : s.edges.Present target
  · rw [ite_eq_left present]
    simp only [Option.isNone, present, true_and]
  · rw [ite_eq_right present]
    simp only [Option.isNone, present, Bool.false_eq_true, false_and]

end Tl.Cli
