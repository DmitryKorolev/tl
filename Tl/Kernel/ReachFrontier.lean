/-
`Tl.Kernel.ReachFrontier` — the BFS frontier sequence of the O(V+E) reach engine,
and the proved "processed-once" structural invariant (ADR-0023 efficiency tiering,
the *provable-shape* tier).

The reference frontier sequence partitions the reachable set:
`reachClosure_eq_flatMap_frontier` concatenates it in BFS order,
`reachFrontier_disjoint` makes its layers pairwise disjoint, and
`reachFrontier_subset_present` bounds them by the present issue universe.

`reachBFSgoTrace` records expansion batches from the same traversal that
`reachBFSgo` executes. Its flattened batches agree with the reference frontiers
(`reachBFSgoTrace_flatten`) and are duplicate-free for duplicate-free seeds
(`reachBFSgoTrace_flatten_nodup`). Each batch feeds its adjacency entries to the
shared discovery fold. The theorem concerns these source-level operations.
Compiled latency and hash table costs have the separate ADR-0023 evidence.
-/
import Tl.Kernel.ReachBFS

namespace Tl.Kernel

open Tl.Crdt

namespace State

/-! ## The BFS frontier sequence -/

/-- The breadth-first frontier discovered at round `k`: the seed at round 0, then
    each subsequent layer is the engine's `bfsLayer` over the accumulated closure
    and the previous frontier — exactly the frontier `reachBFSLgo` threads. -/
def reachFrontier (succ : IssueId → List IssueId) (seed : List IssueId) : Nat → List IssueId
  | 0 => seed
  | k + 1 => bfsLayer succ (reachClosure succ k seed) (reachFrontier succ seed k)

/-- `reachClosure` is duplicate-free for a nodup seed (each round is a `dedup`). -/
theorem reachClosure_nodup (succ : IssueId → List IssueId) (seed : List IssueId)
    (hnd : seed.Nodup) : (n : Nat) → (reachClosure succ n seed).Nodup
  | 0 => hnd
  | n + 1 => by rw [reachClosure_succ]; exact reachStep_nodup succ _

/-! ## The layer decomposition: closure grows by exactly the next frontier -/

/-- **Keystone.** Each round grows the closure by appending precisely the next
    frontier: `reachClosure (k+1) = reachClosure k ++ reachFrontier (k+1)`. The
    induction carries the split `reachClosure k = reachClosure (k-1) ++ reachFrontier k`
    (the IH) into `reachStep_eq_append_layer`, whose `below = reachClosure (k-1)` is
    already `succ`-closed (its out-edges are in the next closure). -/
theorem reach_frontier_decomp (succ : IssueId → List IssueId) (seed : List IssueId)
    (hnd : seed.Nodup) :
    (k : Nat) → reachClosure succ (k + 1) seed
      = reachClosure succ k seed ++ reachFrontier succ seed (k + 1)
  | 0 => by
    rw [reachClosure_succ]
    exact reachStep_eq_append_layer succ seed [] seed hnd (List.nil_append seed).symm
      (by intro y hy; rw [List.mem_flatMap] at hy; obtain ⟨a, ha, _⟩ := hy; exact nomatch ha)
  | k + 1 => by
    rw [reachClosure_succ]
    refine reachStep_eq_append_layer succ (reachClosure succ (k + 1) seed)
      (reachClosure succ k seed) (reachFrontier succ seed (k + 1))
      (reachClosure_nodup succ seed hnd (k + 1)) (reach_frontier_decomp succ seed hnd k) ?_
    intro y hy
    rw [List.mem_flatMap] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    rw [reachClosure_succ]
    exact mem_reachStep.mpr (Or.inr ⟨x, hx, hxy⟩)

/-- **Union = closure (BFS-ordered).** The frontiers `reachFrontier 0 … n`, in
    order, concatenate to `reachClosure n` — the reachable set is the disjoint
    union of the layers, listed in discovery order. -/
theorem reachClosure_eq_flatMap_frontier (succ : IssueId → List IssueId) (seed : List IssueId)
    (hnd : seed.Nodup) :
    (n : Nat) → reachClosure succ n seed = (List.range (n + 1)).flatMap (reachFrontier succ seed)
  | 0 => by
    show reachClosure succ 0 seed = (List.range 1).flatMap (reachFrontier succ seed)
    rw [List.range_succ, List.range_zero, List.nil_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rfl
  | n + 1 => by
    have hrange : (List.range (n + 2)).flatMap (reachFrontier succ seed)
        = (List.range (n + 1)).flatMap (reachFrontier succ seed)
          ++ reachFrontier succ seed (n + 1) := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
    rw [hrange, reach_frontier_decomp succ seed hnd n,
      reachClosure_eq_flatMap_frontier succ seed hnd n]

/-! ## Pairwise disjointness: each node lands in exactly one frontier -/

/-- A node in frontier `j ≤ k` is in the accumulated closure at `k`. -/
theorem reachFrontier_subset_closure (succ : IssueId → List IssueId) (seed : List IssueId)
    (hnd : seed.Nodup) {j k : Nat} (hjk : j ≤ k) :
    reachFrontier succ seed j ⊆ reachClosure succ k seed := by
  intro a ha
  rw [reachClosure_eq_flatMap_frontier succ seed hnd k, List.mem_flatMap]
  exact ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hjk), ha⟩

/-- A node freshly discovered at round `k+1` is not in the closure at `k` (the
    `bfsLayer` `∉ acc` filter — the structural fact a re-scan engine would lose). -/
theorem mem_reachFrontier_succ_notMem (succ : IssueId → List IssueId) (seed : List IssueId)
    {k : Nat} {a : IssueId} (ha : a ∈ reachFrontier succ seed (k + 1)) :
    a ∉ reachClosure succ k seed := by
  have ha' : a ∈ bfsLayer succ (reachClosure succ k seed) (reachFrontier succ seed k) := ha
  rw [mem_bfsLayer] at ha'
  exact ha'.2

/-- Frontiers at distinct rounds are disjoint (the strictly-increasing-rounds
    direction): a node in an earlier layer is absent from every later one. -/
theorem reachFrontier_disjoint_lt (succ : IssueId → List IssueId) (seed : List IssueId)
    (hnd : seed.Nodup) {i j : Nat} (hij : i < j) (a : IssueId)
    (hai : a ∈ reachFrontier succ seed i) : a ∉ reachFrontier succ seed j := by
  cases j with
  | zero => exact absurd hij (Nat.not_lt_zero i)
  | succ m =>
    intro haj
    exact mem_reachFrontier_succ_notMem succ seed haj
      (reachFrontier_subset_closure succ seed hnd (Nat.lt_succ_iff.mp hij) hai)

/-- **Each reachable node lands in exactly one frontier.** Existence is the union
    decomposition; uniqueness is pairwise disjointness. -/
theorem reachClosure_mem_unique_frontier (succ : IssueId → List IssueId) (seed : List IssueId)
    (hnd : seed.Nodup) (n : Nat) {a : IssueId} (ha : a ∈ reachClosure succ n seed) :
    ∃! k, k ≤ n ∧ a ∈ reachFrontier succ seed k := by
  rw [reachClosure_eq_flatMap_frontier succ seed hnd n, List.mem_flatMap] at ha
  obtain ⟨k, hk, hak⟩ := ha
  refine ⟨k, ⟨Nat.lt_succ_iff.mp (List.mem_range.mp hk), hak⟩, ?_⟩
  rintro k' ⟨_, hak'⟩
  by_contra hne
  rcases Nat.lt_or_ge k' k with hlt | hge
  · exact reachFrontier_disjoint_lt succ seed hnd hlt a hak' hak
  · exact reachFrontier_disjoint_lt succ seed hnd (lt_of_le_of_ne hge (Ne.symm hne)) a hak hak'

/-! ## Each frontier ⊆ presentIssues -/

/-- Every frontier stays within a universe closed under `succ`. -/
theorem reachFrontier_subset_universe (succ : IssueId → List IssueId) {U seed : List IssueId}
    (hsU : seed ⊆ U) (hU : ∀ x ∈ U, succ x ⊆ U) :
    (k : Nat) → reachFrontier succ seed k ⊆ U
  | 0 => hsU
  | k + 1 => by
    intro a ha
    have ha' : a ∈ bfsLayer succ (reachClosure succ k seed) (reachFrontier succ seed k) := ha
    rw [mem_bfsLayer, List.mem_flatMap] at ha'
    obtain ⟨⟨x, hx, hxa⟩, _⟩ := ha'
    exact hU x (reachFrontier_subset_universe succ hsU hU k hx) hxa

/-- **Each frontier ⊆ `presentIssues`** for any successor that stays present
    (`liveBlockersSucc`, `kindSucc`, … via the `_subset_present` lemmas). -/
theorem reachFrontier_subset_present (s : State) (succ : IssueId → List IssueId)
    (seed : List IssueId) (hsp : seed ⊆ s.presentIssues)
    (hsucc : ∀ x, succ x ⊆ s.presentIssues) (k : Nat) :
    reachFrontier succ seed k ⊆ s.presentIssues :=
  reachFrontier_subset_universe succ hsp (fun x _ => hsucc x) k

/-! ## Processed-once: each node's out-edges folded exactly once -/

/-- **Each edge folded once.** Across a fuel-`n` run the engine expands the
    frontiers `reachFrontier 0 … (n-1)`; their concatenation is `reachClosure (n-1)`
    — duplicate-free — so each reachable node's out-edges are folded in exactly its
    own round (≤ E edge-examinations, ≤ V node-insertions total). -/
theorem reachExpanded_nodup (succ : IssueId → List IssueId) (seed : List IssueId)
    (hnd : seed.Nodup) (n : Nat) :
    ((List.range n).flatMap (reachFrontier succ seed)).Nodup := by
  cases n with
  | zero => rw [List.range_zero, List.flatMap_nil]; exact List.nodup_nil
  | succ m =>
    rw [← reachClosure_eq_flatMap_frontier succ seed hnd m]
    exact reachClosure_nodup succ seed hnd m

/-! ## Reference expansion sequence -/

/-- A reference sequence defined by the list engine's layer recurrence. -/
def reachExpandTrace (succ : IssueId → List IssueId) :
    Nat → List IssueId → List IssueId → List (List IssueId)
  | 0, _, _ => []
  | n + 1, acc, frontier =>
    frontier :: reachExpandTrace succ n (acc ++ bfsLayer succ acc frontier)
      (bfsLayer succ acc frontier)

/-- The engine's per-round inputs from state `(reachClosure k, reachFrontier k)` are
    `reachFrontier k, reachFrontier (k+1), …` — the fresh layers, not the closures. -/
theorem reachExpandTrace_frontier (succ : IssueId → List IssueId) (seed : List IssueId)
    (hnd : seed.Nodup) :
    (n k : Nat) →
    reachExpandTrace succ n (reachClosure succ k seed) (reachFrontier succ seed k)
      = (List.range' k n).map (reachFrontier succ seed)
  | 0, _ => rfl
  | n + 1, k => by
    show reachFrontier succ seed k :: reachExpandTrace succ n
          (reachClosure succ k seed
            ++ bfsLayer succ (reachClosure succ k seed) (reachFrontier succ seed k))
          (bfsLayer succ (reachClosure succ k seed) (reachFrontier succ seed k))
       = (List.range' k (n + 1)).map (reachFrontier succ seed)
    rw [show bfsLayer succ (reachClosure succ k seed) (reachFrontier succ seed k)
          = reachFrontier succ seed (k + 1) from rfl,
      ← reach_frontier_decomp succ seed hnd k,
      reachExpandTrace_frontier succ seed hnd n (k + 1), List.range'_succ, List.map_cons]

/-- The reference expansion sequence lists frontiers 0 through n − 1. -/
theorem reachExpandTrace_eq (succ : IssueId → List IssueId) (seed : List IssueId)
    (hnd : seed.Nodup) (n : Nat) :
    reachExpandTrace succ n seed seed = (List.range n).map (reachFrontier succ seed) := by
  rw [List.range_eq_range']
  exact reachExpandTrace_frontier succ seed hnd n 0

/-- The flattened reference sequence contains each expanded node at most once. -/
theorem reachExpandTrace_flatten_nodup (succ : IssueId → List IssueId) (seed : List IssueId)
    (hnd : seed.Nodup) (n : Nat) :
    (reachExpandTrace succ n seed seed).flatten.Nodup := by
  rw [reachExpandTrace_eq succ seed hnd n]
  show ((List.range n).flatMap (reachFrontier succ seed)).Nodup
  exact reachExpanded_nodup succ seed hnd n

/-! ## Expansion events of the shared traversal -/

/-- A trailing empty frontier contributes nothing: every later layer is empty. -/
theorem reachExpandTrace_nil_flatten (succ : IssueId → List IssueId) :
    (n : Nat) → (acc : List IssueId) → (reachExpandTrace succ n acc []).flatten = []
  | 0, _ => rfl
  | n + 1, acc => by
    show (([] : List IssueId)
          :: reachExpandTrace succ n (acc ++ bfsLayer succ acc []) (bfsLayer succ acc [])).flatten = []
    rw [show bfsLayer succ acc ([] : List IssueId) = [] from rfl, List.append_nil,
      List.flatten_cons, List.nil_append, reachExpandTrace_nil_flatten succ n acc]

/-- The shipped engine's recorded inputs flatten to the same nodes as the reference's
    (the early-exit only drops trailing empty layers) — a representation refinement
    reusing `reachBFSgo_eq`'s visited-set invariant (`bfsFold_spec`). -/
theorem reachBFSgoTrace_flatten (succ : IssueId → List IssueId) :
    (n : Nat) → (vis : Std.HashSet IssueId) → (accRev frontier : List IssueId) →
    (∀ z, vis.contains z = true ↔ z ∈ accRev.reverse) →
    (reachBFSgoTrace succ n vis accRev frontier).flatten
      = (reachExpandTrace succ n accRev.reverse frontier).flatten
  | 0, _, _, _, _ => rfl
  | n + 1, vis, accRev, frontier, hvis => by
    rw [reachBFSgoTrace_succ]
    by_cases hfe : frontier.isEmpty = true
    · have hfnil : frontier = [] := List.isEmpty_iff.mp hfe
      rw [ite_eq_left hfe, hfnil]
      exact (reachExpandTrace_nil_flatten succ (n + 1) accRev.reverse).symm
    · rw [ite_eq_right hfe]
      obtain ⟨hout, hvis'⟩ := bfsFold_spec (frontier.flatMap succ) accRev.reverse [] vis
        (fun z => by rw [List.append_nil]; exact hvis z)
      have hlayer : ((frontier.flatMap succ).foldl bfsStepFn (vis, [])).2
                  = (bfsLayer succ accRev.reverse frontier).reverse := by
        rw [hout, List.append_nil]
        unfold State.bfsLayer
        congr 2
        apply List.filter_congr
        intro w _
        rw [List.append_nil]
      have hp1 : ∀ z, ((frontier.flatMap succ).foldl bfsStepFn (vis, [])).1.contains z = true
                    ↔ z ∈ (((frontier.flatMap succ).foldl bfsStepFn (vis, [])).2 ++ accRev).reverse := by
        intro z
        rw [hvis' z, List.reverse_append, List.mem_append, List.mem_append, List.mem_reverse,
          List.mem_reverse]
      rw [List.flatten_cons,
        show reachExpandTrace succ (n + 1) accRev.reverse frontier
            = frontier :: reachExpandTrace succ n (accRev.reverse ++ bfsLayer succ accRev.reverse frontier)
                (bfsLayer succ accRev.reverse frontier) from rfl,
        List.flatten_cons]
      congr 1
      rw [reachBFSgoTrace_flatten succ n _ _ _ hp1, hlayer, List.reverse_append,
        List.reverse_reverse]

/-- With a duplicate-free seed, the shared traversal requests each node's
    expansion at most once. Each request uses the same discovery operation in
    production and in the trace interpretation. -/
theorem reachBFSgoTrace_flatten_nodup (succ : IssueId → List IssueId) (seed : List IssueId)
    (hnd : seed.Nodup) (n : Nat) :
    (reachBFSgoTrace succ n (hashSetOf seed) seed.reverse seed).flatten.Nodup := by
  rw [reachBFSgoTrace_flatten succ n (hashSetOf seed) seed.reverse seed
        (by intro z; rw [List.reverse_reverse, Std.HashSet.contains_iff_mem, mem_hashSetOf]),
      List.reverse_reverse]
  exact reachExpandTrace_flatten_nodup succ seed hnd n

end State

end Tl.Kernel
