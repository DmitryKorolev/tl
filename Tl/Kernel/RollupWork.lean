/- The batched rollup spends at most one unit on any selected event. The
    proof follows the shared traversal through descendants, siblings and roots.
    Recursive work is charged to an insertion into the memo; work on the active
    parent’s own list is charged to the shrinking suffix in its child loop. -/
import Tl.Kernel.RollupFast

namespace Tl.Kernel.State

/-- Observe one issue's memo miss, or consumption of one position in its child
    list. Position zero is the last child. Suffix positions distinguish edges
    even when their endpoints coincide. -/
inductive RollupEvent where
  | miss (issue : IssueId)
  | child (parent : IssueId) (positionFromEnd : Nat)

namespace RollupEvent

private def owner : RollupEvent → IssueId
  | .miss i | .child i _ => i

private def missCount : RollupEvent → IssueId → Nat
  | .miss i, j => if i = j then 1 else 0
  | .child .., _ => 0

private def cellCount : RollupEvent → List IssueId → List IssueId → Nat
  | .child i n, j :: _, _ :: rest => if i = j ∧ n = rest.length then 1 else 0
  | _, _, _ => 0

/-- Contribution of the current parent's own child loop, apart from recursion
    into children. A suffix contains the watched position exactly when it is
    long enough. -/
private def own : RollupEvent → List IssueId → List IssueId → Nat
  | .child i n, j :: _, cs => if i = j ∧ n < cs.length then 1 else 0
  | _, _, _ => 0

private theorem own_nil (q : RollupEvent) (path : List IssueId) : q.own path [] = 0 := by
  cases q <;> cases path <;> simp only [own, List.length_nil, Nat.not_lt_zero,
    and_false, ite_false]

private theorem own_cons (q : RollupEvent) (path : List IssueId) (c : IssueId)
    (cs : List IssueId) : q.own path (c :: cs) = q.cellCount path (c :: cs) + q.own path cs := by
  cases q with
  | miss => cases path <;> rfl
  | child i n =>
    cases path with
    | nil => rfl
    | cons j path =>
      simp only [own, cellCount, List.length_cons]
      by_cases same : i = j
      · simp only [same, true_and]
        rcases Nat.lt_trichotomy n cs.length with lt | eq | gt
        · simp only [lt, Nat.lt_succ_of_lt lt, Nat.ne_of_lt lt, ite_true, ite_false]
        · simp only [eq, Nat.lt_succ_self, Nat.lt_irrefl, ite_true, ite_false]
        · simp only [Nat.not_lt.mpr (Nat.succ_le_of_lt gt), Nat.not_lt.mpr (Nat.le_of_lt gt),
            Nat.ne_of_gt gt, ite_false]
      · simp only [same, false_and, ite_false]

end RollupEvent

/-- A writer interpretation counts the selected event across every monadic bind. -/
structure RollupCount (α : Type) where
  result : α
  count : Nat

instance : Monad RollupCount where
  pure x := ⟨x, 0⟩
  bind x f :=
    let y := f x.result
    ⟨y.result, x.count + y.count⟩

private def recordMiss (q : RollupEvent) (s : State) (i : IssueId) : RollupCount Status :=
  ⟨(s.issueData i).statusOf, q.missCount i⟩
private def recordCell (q : RollupEvent) (p : List IssueId) (c : IssueId) (cs : List IssueId)
    (m : Std.HashMap IssueId Status) : RollupCount (Option Status) :=
  ⟨m[c]?, q.cellCount p (c :: cs)⟩

def effStatusAllCount (s : State) (q : RollupEvent) : RollupCount (Std.HashMap IssueId Status) :=
  effStatusAllWith (recordMiss q s) (recordCell q) s

private abbrev Memo := Std.HashMap IssueId Status

/-- Descendant work can spend one unit only when the owner enters the memo.
    An owner already on the active path cannot be entered by a descendant. -/
private structure Accounts (q : RollupEvent) (path : List IssueId) (m m' : Memo) (n : Nat) : Prop where
  budget : (m[q.owner]?).isSome.toNat + n ≤ (m'[q.owner]?).isSome.toNat
  active : q.owner ∈ path → n = 0

private theorem Accounts.idle (q : RollupEvent) (p : List IssueId) (m : Memo) :
    Accounts q p m m 0 := ⟨Nat.le_refl _, fun _ => rfl⟩

private theorem Accounts.seq {q p m₀ m₁ m₂ a b}
    (h : Accounts q p m₀ m₁ a) (k : Accounts q p m₁ m₂ b) :
    Accounts q p m₀ m₂ (a + b) := by
  constructor
  · rw [← Nat.add_assoc]
    exact (Nat.add_le_add_right h.budget b).trans k.budget
  · intro mem
    rw [h.active mem, k.active mem]

private theorem Accounts.finish {q : RollupEvent} {path i m m' n} (v : Status)
    (cs : List IssueId) (fresh : m[i]? = none) (off : i ∉ path)
    (h : Accounts q (i :: path) m m' n) :
    Accounts q path m (m'.insert i v) (q.missCount i + (q.own (i :: path) cs + n)) := by
  by_cases same : q.owner = i
  · have zero := h.active (List.mem_cons.mpr (Or.inl same))
    constructor
    · rw [zero, same, fresh, Std.HashMap.getElem?_insert_self]
      cases q with
      | miss j =>
        change j = i at same
        simp only [RollupEvent.missCount, RollupEvent.own, same, ite_true]
        exact Nat.le_refl _
      | child j k =>
        change j = i at same
        simp only [RollupEvent.missCount, RollupEvent.own, same, true_and]
        split <;> first | exact Nat.le_refl _ | exact Nat.zero_le _
    · exact fun mem => False.elim (off (same ▸ mem))
  · have noMiss : q.missCount i = 0 := by
      cases q <;> simp_all only [RollupEvent.owner, RollupEvent.missCount, ite_false]
    have noOwn : q.own (i :: path) cs = 0 := by
      cases q <;> simp_all only [RollupEvent.owner, RollupEvent.own, false_and, ite_false]
    rw [noMiss, noOwn, Nat.zero_add, Nat.zero_add]
    constructor
    · rw [Std.HashMap.getElem?_insert, ite_eq_right (fun eq => same (eq_of_beq eq).symm)]
      exact h.budget
    · exact fun mem => h.active (List.mem_cons_of_mem i mem)

private def VisitSpec (q : RollupEvent) (p : List IssueId) (m : Memo)
    (v : Memo × Status) (run : RollupCount (Memo × Status)) : Prop :=
  ∃ n, run = ⟨v, n⟩ ∧ Accounts q p m v.1 n

private def KidsSpec (q : RollupEvent) (p cs : List IssueId) (m : Memo)
    (v : Memo × Bool) (run : RollupCount (Memo × Bool)) : Prop :=
  ∃ n, run = ⟨v, q.own p cs + n⟩ ∧ Accounts q p m v.1 n

private theorem visitIdle (q : RollupEvent) (p : List IssueId) (m : Memo) (v : Status) :
    VisitSpec q p m (m, v) (pure (m, v)) := ⟨0, rfl, Accounts.idle ..⟩

private theorem visitLeaf {q : RollupEvent} {p i m} (v : Status)
    (fresh : m[i]? = none) (off : i ∉ p) :
    VisitSpec q p m (m.insert i v, v) ⟨(m.insert i v, v), q.missCount i⟩ := by
  have h := (Accounts.idle q (i :: p) m).finish v [] fresh off
  rw [RollupEvent.own_nil, Nat.zero_add, Nat.add_zero] at h
  exact ⟨q.missCount i, rfl, h⟩

private theorem kidsCons {q : RollupEvent} {p m c cs v w}
    {child : RollupCount (Memo × Status)} {rest : Memo → RollupCount (Memo × Bool)}
    (hc : VisitSpec q p m v child) (hr : KidsSpec q p cs v.1 w (rest v.1)) :
    KidsSpec q p (c :: cs) m (w.1, v.2.closed && w.2) (do
      let _ ← (⟨(), q.cellCount p (c :: cs)⟩ : RollupCount Unit)
      let x ← child
      let y ← rest x.1
      pure (y.1, x.2.closed && y.2)) := by
  obtain ⟨a, rfl, ha⟩ := hc
  obtain ⟨b, hb, hac⟩ := hr
  refine ⟨a + b, ?_, ha.seq hac⟩
  dsimp only [Bind.bind, Pure.pure, instMonadRollupCount, recordCell]
  rw [hb, RollupEvent.own_cons]
  simp only [Nat.add_zero, Nat.add_assoc, Nat.add_left_comm]

mutual

private theorem visitWork (q : RollupEvent) (s : State) (pe : List (IssueId × IssueId))
    (bucket : Std.HashMap IssueId (List IssueId)) (hb : bucket = bucketBy pe)
    (p : List IssueId) (m : Memo) (i : IssueId) (off : i ∉ p) :
    VisitSpec q p m (rollupVisit s pe bucket hb p m i)
      (rollupVisitWith (recordMiss q s) (recordCell q) s pe bucket hb p m i) := by
  rw [rollupVisit_step, rollupVisitWith]
  cases hm : m[i]? with
  | some v => exact visitIdle ..
  | none =>
    dsimp only [Bind.bind, Pure.pure, instMonadRollupCount, recordMiss]
    by_cases cancelled : (s.issueData i).statusOf = Status.Cancelled
    · simp only [ite_eq_left cancelled]
      exact visitLeaf _ hm off
    · simp only [ite_eq_right cancelled]
      by_cases empty : (bucket[i]?.getD []).reverse.isEmpty = true
      · simp only [ite_eq_left empty]
        exact visitLeaf _ hm off
      · simp only [ite_eq_right empty]
        let cs := (bucket[i]?.getD []).reverse
        obtain ⟨n, run, budget⟩ := kidsWork q s pe bucket hb (i :: p) m cs
        rw [run]
        exact ⟨_, rfl, budget.finish _ cs hm off⟩
termination_by
  ((s.presentIssues.filter (fun x => !p.contains x && x != i)).length, pe.length + 1)
decreasing_by
  rw [← filter_path_cons]
  apply Prod.Lex.right
  exact Nat.lt_succ_of_le (by rw [kidsBucket_eq hb i]; exact length_kidsOfEdges_le pe i)

private theorem kidsWork (q : RollupEvent) (s : State) (pe : List (IssueId × IssueId))
    (bucket : Std.HashMap IssueId (List IssueId)) (hb : bucket = bucketBy pe)
    (p : List IssueId) (m : Memo) (cs : List IssueId) :
    KidsSpec q p cs m (rollupKids s pe bucket hb p m cs)
      (rollupKidsWith (recordMiss q s) (recordCell q) s pe bucket hb p m cs) := by
  cases cs with
  | nil =>
    rw [rollupKids_step, rollupKidsWith]
    refine ⟨0, ?_, Accounts.idle ..⟩
    rw [RollupEvent.own_nil]
    rfl
  | cons c rest =>
    rw [rollupKids_step, rollupKidsWith]
    dsimp only
    dsimp only [Bind.bind, Pure.pure, instMonadRollupCount, recordCell]
    let next := fun memo => rollupKidsWith (recordMiss q s) (recordCell q) s pe bucket hb p memo rest
    cases hm : m[c]? with
    | some v =>
      exact kidsCons (c := c) (cs := rest) (rest := next) (visitIdle q p m v)
        (kidsWork q s pe bucket hb p m rest)
    | none =>
      by_cases active : p.contains c = true
      · simp only [dite_eq_left active]
        exact kidsCons (c := c) (cs := rest) (rest := next) (visitIdle q p m .Open)
          (kidsWork q s pe bucket hb p m rest)
      · simp only [dite_eq_right active]
        by_cases present : s.hasIssue c
        · simp only [dite_eq_left present]
          exact kidsCons (c := c) (cs := rest) (rest := next)
            (visitWork q s pe bucket hb p m c (fun h => active (List.contains_iff_mem.mpr h)))
            (kidsWork q s pe bucket hb p (rollupVisit s pe bucket hb p m c).1 rest)
        · simp only [dite_eq_right present]
          exact kidsCons (c := c) (cs := rest) (rest := next) (visitIdle q p m _)
            (kidsWork q s pe bucket hb p m rest)
termination_by
  ((s.presentIssues.filter (fun x => !p.contains x)).length, cs.length)
decreasing_by
  all_goals first
    | exact Prod.Lex.right _ (Nat.lt_succ_self _)
    | (apply Prod.Lex.left
       apply length_filter_lt_of_mem
       · exact (Tl.Crdt.OrSet.mem_presentElements s.issues c).mpr present
       · cases e : p.contains c with
         | true => exact absurd e active
         | false => rfl)

end

private theorem rootsWork (s : State) (q : RollupEvent) (pe : List (IssueId × IssueId))
    (bucket : Std.HashMap IssueId (List IssueId)) (hb : bucket = bucketBy pe)
    (roots : List IssueId) (m : Memo) :
    let run := roots.foldlM (fun memo i => do
      let (next, _) ← rollupVisitWith (recordMiss q s) (recordCell q) s pe bucket hb [] memo i
      return next) m
    let out := roots.foldl (fun memo i => (rollupVisit s pe bucket hb [] memo i).1) m
    ∃ n, run = ⟨out, n⟩ ∧ Accounts q [] m out n := by
  induction roots generalizing m with
  | nil => exact ⟨0, rfl, Accounts.idle ..⟩
  | cons i rest ih =>
    obtain ⟨a, ha, used⟩ := visitWork q s pe bucket hb [] m i (List.not_mem_nil)
    obtain ⟨b, hrest, used'⟩ := ih (rollupVisit s pe bucket hb [] m i).1
    refine ⟨a + b, ?_, used.seq used'⟩
    simp only [List.foldlM_cons, List.foldl_cons, ha]
    dsimp only [Bind.bind, Pure.pure, instMonadRollupCount] at hrest ⊢
    rw [hrest]
    rfl

/-- Recording a work event preserves the entire production memo. -/
theorem effStatusAllCount_result (s : State) (q : RollupEvent) :
    (effStatusAllCount s q).result = effStatusAllH s := by
  obtain ⟨_, run, _⟩ := rootsWork s q s.parentEdgesFast _ rfl s.presentIssues ∅
  rw [effStatusAllCount, effStatusAllWith, run, effStatusAllH_fold]

/-- Across the complete production query, each issue is evaluated on a miss at
    most once, and each position of its child list is consumed at most once. -/
theorem effStatusAllCount_le_one (s : State) (q : RollupEvent) :
    (effStatusAllCount s q).count ≤ 1 := by
  obtain ⟨n, run, account⟩ := rootsWork s q s.parentEdgesFast _ rfl s.presentIssues ∅
  rw [effStatusAllCount, effStatusAllWith, run]
  exact (Nat.le_add_left n _).trans (account.budget.trans (Bool.toNat_le _))

end Tl.Kernel.State
