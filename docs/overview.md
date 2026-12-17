# Overview — what tl proves, tests, and trusts

> This is the claim table: what the verified core proves, what tests cover,
> and what is trusted at the boundary. The kernel (`Tl/Crdt/`, `Tl/Kernel/`)
> is fully defined and total, and its stated theorem set is proved; the
> **Proof status** subsection below records each theorem. A provable property
> is never replaced by a test (AGENTS.md Definition-of-Done #5): shell
> behaviour outside the kernel is tested, and only what can be neither proved
> nor tested is a carried assumption under **Trusted**.
> The I/O shell is covered by the tests in `Tests/`: `Tl/Format` (Crockford,
> the record envelope, the record↔Op codec over the full v1 verb enum, the
> ISO-8601 instant codec, ids), `Tl/Hash` (SHA-256), `Tl/Store` (the ADR-0019
> native shim and discovery, segments, materialize, the locked write path,
> clock/replica recovery), `Tl/Clock`, `Tl/Cli` (the verbs with `--json`,
> dispatch, `init`), `Tl/Sync` (the `refs/tl/log` plumbing, the complete-line
> union merge, the local worktree leg `tl sync`, the read-time refresh, the
> remote fetch/union/push leg, and ADR-0021 auto-sync: the best-effort local
> publish after every write and the pre-transact absorb before a write's
> guards, ADR-0016), and `Tl/Import` (the ADR-0005 one-shot deterministic bulk
> importer: JSONL records → a seed op-log under a deterministic single-writer
> import replica; ids and nonces derive from the source via SHA-256, fallback
> timestamps from a fixed base plus a per-record ordinal, causality-clamped, so
> re-import is byte-stable; dangling edge endpoints are skipped and disclosed).

The discipline: prove inside the TCB, test outside it
([ADR-0004](adr/ADR-0004-verified-kernel-tcb-boundary.md)). A claim is
either a Lean theorem about the kernel, a test about the I/O shell, or a
carried assumption (the Trusted section below) — never a vibe.

## Proved (kernel theorems)

| Claim | Statement (shape) | ADR |
|---|---|---|
| Import metadata | Looking up a reserved source reference, source tag, or resolved structured duplicate target in the generated seed metadata returns the reserved value for every explicit source metadata map. Collision disclosures name exactly the reserved keys with a different supplied value. | 0005 |
| Import seed | A missing structured duplicate target leaves no duplicate metadata key. A present target retains its mapped issue ID. The label and edge lists contain each distinct input value once and are sublists of their inputs. When the claim physical time is at most the close physical time, the packed claim timestamp is strictly earlier. | 0005 |
| Lifecycle provenance | The stored closed status has a timestamp exactly when its winning status write is terminal. A claim timestamp belongs to the winning in-progress write if its stamp is the latest claim stamp. Permuting the operation list preserves both the per-issue and batched create and claim provenance, with the actor breaking exact create-stamp ties. | 0008 |
| Indexed CLI projections | For a view built from a loaded snapshot, effective status, blocked and deferred agree with the reference projections for every ID. Canonical parent agrees for every present child. | 0024 |
| Import hash inputs | The first colon separates a validated source tag from any source ID or replica fingerprint. In the nonce input the fixed-width target disambiguates records, conditional on distinct records receiving distinct issue IDs. | 0005, 0007 |
| CRDT convergence | the state join (issues/edges/labels OR-Sets, scalar LWW-registers, and the per-key-LWW `meta` map) is commutative, associative, idempotent ⇒ replicas with the same op-set materialize identical state | 0002, 0004 |
| Fold order/dup-insensitivity | `fold (π ops) = fold ops`; `fold (ops ++ ops) = fold ops` (the git-concat requirement) | 0001, 0004 |
| Fold-cache lookup | The indexed passes return the same validity verdict and suffix operations as first-match scans. Each pass inserts one entry per index row and issues at most one lookup per query row. Hash-table probes and elapsed time are outside this entry count. | 0022, 0023 |
| Shared quarantine | For a given replica and exact target bytes, the production index contains a target exactly when a valid marker names it. Transport union takes the logical OR of those decisions. Their merge is commutative, associative and idempotent, and a recorded decision survives subsequent merges. | 0008 |
| Refresh marker | Every successful segment action in a markable plan leaves every incoming complete line present. Additional unpublished local lines are allowed. Acquisition, byte writes, and marker placement are tested. | 0015, 0016 |
| Crash-tail framing | Trimming at the writer’s committed offset retains a byte prefix. Appending LF-free records there yields exactly the old complete lines followed by the new records. The descriptor operations are tested. | 0008, 0015 |
| Canonical transport union | The production merge emits exactly the union of the input replica IDs. With one segment per replica ID in each input, the output has one segment per ID and preserves exactly the complete lines from either side. Opposite merge directions and replay preserve the canonical bytes per replica. Disk enumeration supplies at most one file per canonical replica ID, and the Git tree reader rejects duplicate names. Byte framing and the merge laws are proved in `Tl/Store/Lines.lean` and `Tl/Sync/Merge.lean`. | 0001, 0004, 0008 |
| `ready` soundness + completeness | `i ∈ ready s now ↔ open ∧ ¬epic ∧ (deferUntil).all (·≤now) ∧ every blocker's effectiveStatus ∈ {done,cancelled}` (epic blockers discharge by rollup, not stored status) | 0004, 0003, 0010 |
| Totality on cyclic/dangling graphs | `ready` / `apply` / `effectiveStatus` / cycle detection total with no acyclicity precondition; dangling edges inert | 0003, 0004 |
| Honest liveness (deadlock-freedom) | one-directional: an open non-epic non-deferred issue with all blockers closed ⇒ `ready` non-empty; a stuck live working set ⇒ a cycle in the readiness-dependency relation `≺` (blocks edges + epic-rollup-on-open-children; pure or mixed-kind) — the only tool-pathological stall | 0003, 0004 |
| Slug disjointness and resolution | `Slug.ne_displayId` states that a valid slug differs from every rendered issue ID. `resolveToken_uniqueSlug` states that lookup returns the unique present issue holding a valid slug. Older logs can contain arbitrary slug strings and merges can introduce duplicate slugs. | 0007 |
| Cycle diagnostic correctness | `cycles s kind` = one **node-set** witness per cyclic SCC of that kind (the SCC's members, sorted — *not* a single simple-cycle path), proved exactly one witness per SCC (`sccWitnesses_same_witness_iff`); `cycles s` also reports readiness-deadlock `≺`-cycles (mixed blocks+parent) so a stuck live set is never undiagnosed (exactly the cyclic SCCs + `≺`-cycles; polynomial, total) | 0003, 0004 |
| Epic rollup | unless manually cancelled, `effectiveStatus e = done ↔ all children closed`; cancel takes precedence; total incl. parent-cycles — a cycle-trapped epic falls back *conservatively* to not-done (`Open`, never its stored status / merge-injected `Done`; `effStatusAux_epic_zero_ne_done`), matching ADR-0003 | 0003 |
| Batched rollup work | Counting a memo miss for one issue or consumption of one child-list position preserves the production memo. Each selected event occurs at most once across all roots in a query (`effStatusAllCount_result`, `effStatusAllCount_le_one`). | 0003, 0023 |
| Invariant preservation | one `apply` preserves valid-status; inherited by every `Op` (endpoint-existence & acyclicity deliberately not invariants — tolerated at read time) | 0004 |
| Close-monotonicity | a `close` op only unblocks: `ready (close s i) ⊇ ready s \ {i}` | 0004 |
| Ready ordering is total | rank ends in the unique `id` ⇒ the `ready` order is unique and deterministic given the same state and `now` (a stable ranked queue to choose from; no atomic take-the-top); the critical-path-weight key is a total function on cyclic graphs | 0004 |
| frame lemma | `relate`/`unrelate`, any `meta` write, any `labels` write, and the per-op `actor` provenance field change neither `ready` nor rollup (the side-channels stay out of the verified core) | 0003, 0008, 0013 |
| CvRDT inflation / monotonicity | `s ≤ apply s o` (each op only moves up the lattice) ⇒ `ops ⊆ ops' → fold ops ≤ fold ops'` (a merge never loses information); with fold-dup-insensitivity, the full state-CvRDT pair. Op-granular: `apply (apply s o) o = apply s o` (at-least-once delivery safe) | 0002, 0004 |
| `ready` time-monotonicity | `now ≤ now' → ready s now ⊆ ready s now'` — time alone never un-readies an item (the defer-dual of close-monotonicity) | 0010, 0004 |
| `why` / `unblocks` correctness | `why s i` = exactly the transitive *unclosed* `blocks`-blockers of `i` (reach⁺ machinery, total on cyclic/dangling); `unblocks s i` = exactly the set closing `i` newly readies, *defined* as the ready-set diff `ready (withClosed s i) \ ready s` so soundness+completeness are unconditional (captures the epic-rollup ripple) | 0003, 0004 |
| Completion explanation | Indexed `whyWork` reaches exactly the root and the live mixed dependency/unfinished-child relation, with no duplicate nodes. Labels identify the precise edge kind; missing or effectively closed endpoints are discharged. Existing dependency-only `why` is unchanged. | 0003, 0004, 0020 |
| claim outcome | `ClaimWon d st actor ↔ status = (st, in_progress) ∧ assignee = (st, actor)` (both registers, stamp- and value-exact; decidable `claimWonB` is what the CLI branches on): a fresh-stamped claim establishes it, the register join arbitrates it exactly across any merge (an iff, so merges never blur won into superseded or back; supersession is stable), and a partial win (assignee kept, status lost) is distinguishable and never `won` | 0013, 0004 |

### Proof status

What is **proved** in `Tl/Kernel/Theorems.lean` (and the layer files). The
`#print axioms`-clean claim below (only `propext` / `Classical.choice` /
`Quot.sound`) is checked by the Lean executable
`lake exe tlverify` from compiled environments on every CI run
and fails otherwise ([ADR-0026](adr/ADR-0026-continuous-integration.md)). It
checks production (`Tl` + `Main`), tests (including a hostile initializer
fixture), its own verifier modules, executable Lean tooling, and the
`tlrelease` release-decision layer (`release/`) — seven scopes in all, each
loaded into its own environment. For each scope
it compares the current filesystem inventory exactly with Lean's actual
imported-module graph, classifies additional first-party imports by their
resolved project-build `.olean` provenance, examines declaration ownership and transitive axioms,
and independently replays each stored safe, total declaration plus its complete
cross-package dependency cone from an empty environment through Lean's kernel.
Audited module initializers are never executed. Lean deliberately excludes
unsafe/partial executable definitions from replay; those cannot justify a safe theorem.
Replay is the semantic backstop for unchecked insertion or a disabled kernel
check: a declaration that was accepted only by bypassing the compiler's normal
check is rejected when replayed. Because inventory is read at runtime,
stale local `.lake` artifacts cannot hide an unimported source file. A source in
a top-level location no scope claims is refused outright. Directory and root
source entries carry their owning scope, and those same typed entries derive
both the top-level claims and that scope's expected-module set, so naming a new
location as claimed cannot hide it from inspection. `lakefile.lean` remains a
distinct fixed configuration exemption because Lake elaborates it before the
gate exists.

The verifier is outside the TCB, and its tier is split. Its *verdict logic* —
the pure functions turning already-collected evidence into a pass/fail
decision — is **proved** in `Verify/Proofs.lean`: `analyze` and the run-wide
assembly above it are characterised as if-and-only-ifs against a `GateClean`
structure that enumerates every condition a scope can be reported for, and the
ADR-0009 import audit is characterised both for silence and for emitting one
finding per rejected edge. Stored-body axiom propagation is proved in both
directions — the axioms filed under a declaration are exactly those reachable
from it along stored-body edges — which matters because that function
reimplements Lean's `collectAxioms` rather than trusting summaries the audited
compilation produced, so its failure mode is a green run with an axiom
unreported. It refuses rather than answering when its bound is exhausted, since
a truncated map would satisfy soundness while missing the axiom that mattered.
The supervision status rule, the import-allowance case split, and the replay
dependency step carry one-directional implications only. The rest of the
*collection* — declaration selection, the replay closure walk, filesystem
inventory, process supervision — stays **tested**, and the propagation
theorems are relative to the constants they are handed: exact over that map,
silent on whether it is the right one.
Neither half is one of the product's proved claims, so neither appears in the
table above and neither gets a landmark; that split and its reasoning are
recorded in [ADR-0026](adr/ADR-0026-continuous-integration.md) and
[the codebase map](codebase-map.md); what the gate checks, arm by arm, is
described in [trust-verifier.md](trust-verifier.md).
Required evidence is typed rather than accumulated in optional clean
arrays: import audit, replay, expected landmarks, seven named scope reports,
inventory findings, typed source-scope ownership, and unclaimed sources must all
reach the verdict. Each scope's observation is typed by *which* scope it is, and
so is the loaded environment it comes from, so the seven cannot be swapped,
duplicated, or observed under one another's names at the call site.
`Tests/VerifyTests.lean` covers each report branch's message and remedy, the
cleanliness of its own base fixture, source inventory
and symlink refusal, the pinned direct-dependency policy and its violation
findings, the scope-claim check, stored-body axiom propagation, an ill-typed
theorem that kernel replay must reject, and the supervision decision driven
against real worker processes. `Tests/VerifyLoadedTests.lean`, on the ordinary
toolchain CI legs, loads the real environment without initializers and covers
module/declaration selection, artifact provenance, stored import rows, a
cross-package replay closure, transitive-axiom observation wiring, and injected
import/replay findings. Empty test groups fail globally; the binary-only
git-floor job produces one skip row, decided by the group itself from the
observed absence of a Lean sysroot rather than from a caller-supplied flag. A
scope
that imports modules but selects no declarations, replays nothing, or reads no
import edges is itself a finding:
the semantic arms are silent when empty, so the gate must not read that as
success. Every live verifier run also loads a hostile exit initializer as
an end-to-end no-execution/provenance/ownership canary. CI
invokes a minimal Lean supervisor, which requires the audited worker's fixed
end-of-run completion verdict as well as status zero. This catches accidental
early exits; it does not authenticate the worker against code deliberately
forging its own public verdict. The worker root, launcher, and workflow are therefore an
explicit review and branch-protection bootstrap, as for every CI gate.

The verifier also pins a landmark theorem for every row of the table above
(except totality, which is definitional and has no named theorem) and for the
named proved anchors of the tested tier below — the `*Fast`/reference bridges,
skew convergence, `ascending_of_sorted`, and the CLI read-facet algebra
(`applyFacets_eq_filter` and the membership, sublist, facet-predicate and
ready-non-widening laws that follow from it). `Tl.Verify.landmarkTheorems` is
the authority on the exact set; this sentence names the groups. That guards the
*names*: a claim here cannot be silently renamed away or downgraded to a
non-theorem. It does not read what a theorem states, nor check the definitions
it quantifies over. The list is itself pinned by `Tests/VerifyTests.lean`, so
retiring a claim takes a deliberate edit in both places rather than one
deletion.

- **Thm 1 — join-semilattice.** `State.merge_comm/assoc/idem` over the whole
  product, composed from the per-layer laws (`AMap`, `FinSet`, `Reg`/`MetaMap`,
  `OrSet`, `IssueData`). `AMap.ext` is axiom-free.
- **Thm 2 — order/duplicate insensitivity.** `fold_eq_of_mem_iff` (same op-set ⇒
  identical state — strong eventual convergence), `fold_perm`, `fold_append_self`.
- **Thm 3 — invariant preservation.** `invariant_apply` (valid status is
  type-level; the enum/`Fin 5` make illegal values unrepresentable).
- **Thm 4 — `ready` soundness + completeness.** `mem_ready_iff`: membership in the
  ranked queue is exactly the readiness predicate (`rankSort_perm` shows the sort
  filters nothing). *Totality* is discharged by `ready`/`effectiveStatus`/`weight`/
  `cycles` being total Lean definitions (fuel / bounded `iterateN`), no `sorry`.
- **Ready-queue sortedness** (`Tl/Kernel/Ranking.lean`). `ready_sorted`: the queue is
  `readyLe`-sorted (`List.Pairwise`). `readyLe` is a total order (`readyLe_total` +
  `readyLe_trans`, the lexicographic cascade priority↑/weight↓/createdAt↑/`id`, via a
  per-level characterization), and insertion sort produces a sorted list
  (`rankInsert_sorted`/`rankSort_sorted`, reusing `rankInsert_perm` for membership).
  Mathlib-free.
- **Thm 8 — CvRDT inflation + idempotent re-delivery.** `le_apply`,
  `fold_le_of_subset`, and `apply_idem`.
- **Thm 6 — cycle-diagnostic correctness** (`Tl/Kernel/Reach.lean`).
  `onCycle_kindSucc_iff` / `onCycle_precSucc_iff`: a node is flagged on a (kind-`k`
  structural, or `≺` readiness-deadlock) cycle iff a successor reaches it back.
  Both ride on `mem_reachClosure_iff` — that `reachClosure` computes the exact
  transitive closure (soundness `batteries`-only; completeness is the Mathlib
  finite-graph saturation argument, ADR-0009 note). `kindSucc` filters dangling
  targets (ADR-0003 §5), keeping reachability present-bounded.
- **Thm 10 — `why` correctness** (`Tl/Kernel/Reach.lean`). `mem_why_iff`: `j ∈ why
  s i` iff `j` is reachable from a direct live blocker through live blockers —
  exactly the transitive *unclosed* blockers. Total on cyclic/dangling.
- **Thm 7 — close-monotonicity** (`Tl/Kernel/CloseMono.lean`, cancel case).
  `close_cancel_monotone`: closing `i` never removes another ready item. The crux
  `effStatusAux_mono` (a status moving toward closed moves any ancestor epic's
  rollup only toward done) is proved by induction on the rollup fuel; the
  `--as done` case is the same argument restricted to non-epics.
- **Thm 5 — honest liveness** (`Tl/Kernel/Reach.lean`, both directions). `liveness`:
  an open, non-epic, non-deferred, materialized issue with no `≺`-predecessor is
  ready. `deadlock_exists`: a *stuck* nonempty live set (every member has a
  `≺`-successor inside it) contains a `≺`-cycle, so `precCycles` always diagnoses
  it (pigeonhole on iterates of a chosen-successor function).
- **Thm 9 — `ready` time-monotonicity.** `ready_time_mono` (via `deferOk_mono`).
- **Epic-rollup correctness** (`Tl/Kernel/RollupSpec.lean`, `Tl/Kernel/RollupAcyclic.lean`).
  `effectiveStatus` meets its ADR-0003 spec: manual-cancel precedence and non-epic =
  stored status unconditionally; and, on an acyclic parent graph (`ParentAcyclic`), an
  epic that is not manually cancelled is `Done` iff every present child is effectively
  closed (`effectiveStatus_epic`), via fuel-irrelevance above the descendant count
  (`effStatusAux_stable`, strong induction on the descendant-closure cardinality).
  The unconditional branches are `effStatusAux_cancelled`, `effStatusAux_nonEpic` and
  `effStatusAux_fuel_congr`. A parent *cycle* exhausts the fuel and falls back
  conservatively: a manual `Cancelled` is honoured, a non-epic reads its stored status,
  and an epic reads `Open`, never its possibly merge-injected stored `Done`
  (`effStatusAux_epic_zero_ne_done`), so a cycle-trapped epic never discharges a
  blocker; `dep cycles` reports it.
- **The rollup recurrence, unconditional** (`Tl/Kernel/RollupSat.lean`; ADR-0003
  rollup recursion shape). With no acyclicity hypothesis, `effectiveStatus i` = cancel ▸
  `Cancelled` | childless ▸ stored | `Done` iff every present child effectively
  closed (`effectiveStatus_recurrence`): closed-ness at fuel `f` is an ascending
  Bool chain (`closedAt_le_succ`), a present-frozen fuel freezes all later fuels
  (`closedAt_freeze_present`, propagated to every later fuel by
  `closedAt_frozen_upto`), and a chain on `M+1` present issues freezes by fuel
  `M` (`exists_closedSet_freeze`, cardinality pigeonhole). Companion: live-cycle
  conservatism (`RollupSpec.effStatusAux_open_on_liveCycle`) — every member of a
  cycle of non-cancelled epics is `Open` at every fuel.
- **The fast-rollup refinement bridge** (`Tl/Kernel/RollupFast.lean`; ADR-0003
  rollup recursion shape). The shipped memoized walk (`effStatusAll` — visiting-path cycle
  detection + memo over a hoisted parent-edge view, `kidsOfEdges_parentEdges`)
  is pointwise equal to the spec: `rollupVisit_sound`/`rollupKids_sound` (mutual
  induction on the walk's own well-founded structure; the path cutoff is exact by
  live-cycle conservatism, the epic step folds against the recurrence), hence
  `effStatusAll_find`, and total agreement `effStatusWith_eq` / `effClosedWith_eq`
  / `isReadyWith_eq` — every spec theorem transfers to the shipped path with no
  re-proof. `rollupVisit_find_hit` proves that a hit returns the original
  memo and cached value. `Tl/Kernel/RollupWork.lean` bounds evaluations on misses
  and visits to child-list positions across the entire fold. Memo probes and
  active-path membership checks may repeat. A compiled scaling test over nested diamonds checks
  repeated descent on memo misses. Decode-side canonicality:
  `AssocList.sorted_of_ascending`/`ascending_of_sorted` (`Tl/Crdt/Map.lean`).
- **The fast-queue refinement bridge** (`Tl/Kernel/ReadyFast.lean`). The shipped
  `ready`/`unblocks`/`why` forms — hoisted present/edge views, rollups through the
  batched map, one cached `RankKey` per candidate, and the O(V+E) frontier closure
  `reachBFS` (proved list-equal to the spec `reachClosure`, `reachBFS_eq`, on the
  nodup adjacency/singleton seeds) —
  are pointwise equal to the spec (`readyFast_eq`/`unblocksFast_eq`/`whyFast_eq`,
  composed from `weightFast_eq`, `isReadyFast_eq`, `keyLe_keyOf_eq`, and the
  sort-map commutation `rankSortK_map`), so ready soundness/completeness/ordering
  and `unblocks`/`why` exactness transfer to the shipped path with no re-proof.
- **The fast-diagnostics refinement bridge** (`Tl/Kernel/CyclesFast.lean`,
  `Tl/Kernel/SccFast.lean`, `Tl/Kernel/Tarjan.lean`). The shipped
  `cycles`/`precCycles`/`hasCycle`/`hasDeadlock` run a checked-certificate SCC
  path: an *unverified* fuel-total Tarjan proposes the partition, the *proved*
  checker `sccCertOk` validates it (coverage, condensation-order monotonicity,
  per-component two-way BFS connectivity — the only reachability input is
  `bfsGo`'s, itself proved, `bfsGo_sound`), and an accepted certificate answers
  `onCycle`/`sameSCC` by component-index equality (`cert_onCycle`/`cert_sameSCC`)
  over hash-hoisted successor views. A rejected certificate falls back to the
  proved cached-closure path, so the result is *unconditionally* pointwise equal
  to the spec (`cyclesFast_eq`/`precCyclesFast_eq`/`hasCycleFast_eq`/
  `hasDeadlockFast_eq`) and the SCC-witness theorems transfer untouched.
  Correctness never depends on the Tarjan core; only speed does — that the
  certificate *accepts* real runs is pinned by tests (`Tests/CrossTests.lean`
  fixtures + random multisets), per the ADR-0004 tiering.
- **SCC-witness enumeration** (`Tl/Kernel/SccProps.lean`). `sccWitnesses` partitions the
  cyclic nodes by SCC exactly: `sameSCC` is an equivalence on present nodes, the
  witnesses cover exactly the present on-cycle nodes (`mem_flatten_sccWitnesses_iff`),
  two cyclic nodes share a witness iff `sameSCC` (`sccWitnesses_same_witness_iff`),
  and each witness is nonempty and absorbs any cyclic node `sameSCC` to a member
  (`sccWitnesses_ne_nil`, `mem_sccWitness_of_sameSCC`).
  Specialised to `cycles k` and `precCycles` (the `dep cycles` / deadlock reports) as
  `mem_flatten_cycles_iff` / `cycles_same_witness_iff` and the `precCycles` pair, via
  the proved `kindSucc`/`precSucc` ⊆ `presentIssues` lemmas.
- **Cycle-repair termination** (`Tl/Kernel/CycleRepair.lean`). The
  `dep cycles` → `dep remove` loop is proved sound and terminating in the
  edge-count form: an `edgeRemove` (any observed set) never creates a kind-`k`
  cycle and every surviving cyclic SCC refines a prior witness
  (`onCycle_edgeRemove`/`hasCycle_edgeRemove`/`cycles_edgeRemove_refine`); a
  well-formed remove of a present kind-`k` edge strictly decreases the present
  kind-`k` edge count (`kindEdgeCount_repairStep_lt`); every reported witness
  is nonempty and holds a present in-witness edge, so a state with no
  effective step left is already cycle-free (`cycles_witness_edge_exists`,
  `hasCycle_eq_false_of_no_effectiveStep`); and no chain of effective repair
  steps exceeds the in-witness present-edge count, with an explicit run — and
  every *maximal* run — ending at `hasCycle = false` within that bound
  (`effectiveChain_length_le`, `repair_terminates`,
  `effectiveChain_maximal_terminates`). The proved hypothesis regime is
  *remove-only*: the chain folds well-formed removes (`observed` = the edge's
  full tag set, the CLI's `dep remove` shape) with **nothing** else
  interleaved — kind-`k`-add-freedom alone is not sufficient, since a
  concurrent `create` can materialize a dangling endpoint and activate inert
  kind-`k` edges into a brand-new cycle. Total on cyclic and dangling graphs.
  The `≤ #SCCs` bound of the every-SCC-is-one-simple-cycle special case is
  deliberately excluded, not deferred: the general edge-count bound is the
  contract.
- **Canonical display parent** (`Tl/Kernel/CanonParent.lean`, ADR-0003 §4).
  Concurrent reparenting leaves several surviving `parent` edges (reported, never
  rejected); `State.canonicalParent` derives the display parent by ranking the
  candidates lexicographically by `(greatest live add-tag, parentId)` and taking
  the maximum (`maxOpt`). *Live* is the corrected tag universe — `liveTagsOf`
  drops the tombstoned tags, so an edge kept present only by a low surviving tag
  never ranks by a higher tag a `dep remove` retired. Proved, total on
  cyclic/dangling graphs (edge presence only; the parent id may be dangling):
  the winner is the `from` of a `Present` parent edge (`canonicalParent_present`);
  its `(maxLiveTag, id)` pair dominates every candidate's
  (`canonicalParent_maximal`); the selection is enumeration-order-invariant,
  unconditional (`canonParentSelect_perm`, the id tie-break mirroring the LWW
  equal-stamp value tie-break); it is `some` exactly when a present parent edge
  into the child exists (`canonicalParent_isSome_iff`); and `maxLiveTag` is
  `some` iff the edge is `Present` (`maxLiveTag_isSome_iff_present`). The pick
  logic lives once in the shared `canonParentSelect`; the CLI's hoisted accessor
  (`Tl.Cli.canonicalParentE`, over `Edge`-keyed tag/tombstone hashes) is proved
  equal to the spec for a present child (`canonicalParentE_eq`, ADR-0024 §3
  bridge) via a new `Edge`-keyed hash probe (`getElem?_hashAssocK_amap`) and the
  parent-bucket bridge (`View.parents_eq`, whose `hasIssue` hypothesis closes the
  child-present candidate-set gap).
- **`unblocks` correctness — exact & unconditional** (`Tl/Kernel/Unblocks.lean`).
  `unblocks` is *defined* as the ready-set diff `ready (withClosed s i) \ ready s`
  (`withClosed` forces `i`'s status to `Cancelled`, the full close effect incl. the
  epic-rollup ripple), so `mem_unblocks_iff` gives soundness *and* completeness with no
  side condition: `j ∈ unblocks s i ↔ j ∈ ready (withClosed s i) ∧ j ∉ ready s`.
  `ready_withClosed_eq_cancel` grounds the projection in the real op (it agrees with
  `apply s (cancelOp i st)` on `ready` when the close wins LWW), giving the operational
  `mem_unblocks_iff_cancel`.
- **Frame lemma** (`Tl/Kernel/Frame.lean`). `effectiveStatus` and `ready` are
  congruences over `(issues, edges, status/priority/defer registers)`, and a
  `metaSet`/`labelAdd`/`labelRemove`/`noteAdd`/`noteRemove` delta fixes all of
  those, so those side-channel writes change neither (`effectiveStatus_*`,
  `ready_*` — the notes journal drives only `updatedAt`, ADR-0027, and no
  scheduling or graph read). The
  `relate` (`related` `edgeAdd`) and `unrelate` (`related` `edgeRemove`) cases
  are both proved **unconditionally** (`effectiveStatus_relate`/`ready_relate`,
  `effectiveStatus_unrelate`/`ready_unrelate`): a second family of congruences
  keyed on the `Blocks`/`Parent` *views* (`childrenOf`/`blockersOf`/
  `dependentsOf`) rather than full `edges` equality (`*_congr_view`), discharged
  by a pair of OR-Set key-filter workhorses
  (`OrSet.presentElements_mergeAdd_filter`,
  `OrSet.presentElements_mergeTombstonesAt_filter`) showing that an add of a
  `Related` element — and a tombstone delta keyed at one — is invisible to any
  `Blocks`/`Parent` filter. The removal side carries no side condition because
  OR-Set tombstones are *element-scoped* (`removed` is a per-element map
  mirroring `adds`, and the edge kind is part of the element key): an `unrelate`
  can only change its own `Related` element's presence, for **any** observed
  payload — malformed or adversarial included — not just under honest stamp
  uniqueness. The `actor` case is not a kernel `Op` field at all.
- **OR-Set add-wins, re-add & removal effectiveness** (`Tl/Crdt/OrSet.lean`).
  ADR-0002's remove semantics as theorems over the element-scoped shape:
  `present_addWins` — an add whose tag a concurrent remove did not observe
  keeps the element present; `present_readd` — after a remove, including one
  that observed every prior tag, a fresh-tag add makes the element present
  again (the OR-Set is not a 2P-set); and
  `not_present_mergeTombstonesAt_of_observed_all` — a remove that observed
  all of an element's add-tags makes it absent, so a degenerate `Present`
  that ignored tombstones cannot satisfy the set. Stamp-freshness reliance in
  the first two is an explicit hypothesis (`st ∉ obs`, `st ∉ removedOf e`),
  discharged in a live system by the Trusted nonce-uniqueness assumption;
  effectiveness carries no such hypothesis.
- **Notes journal** (`Tl/Crdt/Journal.lean`, `Tl/Kernel/NotesInvariant.lean`;
  ADR-0027). Notes are an append-only journal of immutable entries — an OR-Set
  whose element *is* the add-tag, plus a tag-keyed payload map — so the join
  laws (`Journal.merge_comm`/`_assoc`/`_idem`, both legs) reuse the OR-Set
  lemmas and the payload semilattice (`NotePayload.join_*`, lexicographic max
  over the decoded `(text, handle, actor)` tuple, `none` actor below every
  string). Proved: concurrent adds all retained
  (`visible_both_concurrent_adds`); a remove hides its entry in either delivery
  order, by tag value (`not_visible_removeDelta_then_addDelta`); remove-exactness
  unconditional off the observed set (`visible_merge_removeDelta_iff_of_not_mem`)
  and payload non-interference (`payloads_merge_removeDelta`); no resurrection
  over the whole future (`not_visible_merge_of_tombstoned` + `tombstone_mono`);
  and deterministic rendering — the visible entries are strictly stamp-ascending
  (`visibleEntries_pairwise_lt`, canonical-form order with no tie-break levels)
  with a membership characterization (`mem_visibleEntries`) and merge-commutation
  (`visibleEntries_merge_comm`). The two structural hypotheses these carry —
  `SelfTagged` (an element's tags are its own stamp) and `PayloadTotal` (every
  visible entry has a payload, so the render skip case is unreachable) — are
  invariants of the fold, discharged for every materialized state (and the
  shipped cold path via `foldFast_eq_fold`) by `selfTagged_fold` /
  `payloadTotal_fold`. `updatedAt` is the pinned pure-state projection
  (`IssueData.updatedAtStamp`): max over the scalar registers' stamps and the
  journal's add-tags — a `noteAdd` bumps it, a `noteRemove` never does.

Reserved (proved when its feature is built). The destructive-GC set, pinned
with the compaction design (ADR-0008): *fold-preservation* —
`fold ops = snapshot(F) ⊕ fold(ops above F)` for a causally-stable
version-vector frontier `F` (discharge path: filter-partition +
`fold_perm`/`fold_append`); *overlap tolerance* — continuing the fold from `snapshot(stateAt F)` over
any retained superset of the above-`F` ops still yields `fold allOps`
(line-set equality closes it via `fold_append` + `fold_eq_of_mem_iff`),
which makes keep-everything unions and crash-regrowth state-harmless; and
*frontier join* — below-`F` of the pointwise-max of two frontiers is the
union of their below-`F` sets. Causal stability of `F` itself joins the
Trusted section as a tier-3 carried assumption when built. The
non-destructive snapshot needs no reserved theorem: it is the
content-keyed fold cache, already anchored by the proved `fold_append`/`fold_perm`
(ADR-0022), and it discards nothing — so any `tl log --since` cursor stays
serviceable (ADR-0025).

## Tested (I/O shell, outside the TCB)

| Claim | How |
|---|---|
| Release SBOM | `Tests/ReleaseToolTests.lean` renders the SBOM from the repository's `lean-toolchain` and `lake-manifest.json`, checks every pinned dependency revision and the toolchain, and compares rendering from fixed fixture inputs byte for byte with a committed golden document. |
| Serialization round-trip | `parse (render m) = m` over the typed-`Op`+`unknown` model (canonical render); `render (parse l) = l` on canonical lines; preserve-unknown (0008). Covered: the envelope `Record` model (`Tests/RecordTests.lean`) and the record↔Op codec — a pinned canonical line per wire verb, the escape-class bytes, one fail-closed row per decoder branch (`Tests/CodecTests.lean`). The two notes-journal record kinds (`noteAdd`/`noteRemove`, ADR-0027) ride the same battery at `v: 2`: canonical lines round-trip, and a `v: 1` note record, a missing text/handle/observed, and a malformed note handle each fail closed; the retired legacy `notes` key on a `create`/`update` routes to the preserve-unknown bag (never materialized) — pinned in `Tests/StoreTests.lean` |
| bulk import fidelity | **Built + tested** (`cliImportTests`, `Tests/CliTests.lean`): the differential test imports the committed `Tests/fixtures/import-sample.jsonl` and asserts each record materializes to its fields/status/edges (provenance `source: "imported"`) and that `ready` matches the unblocked set the graph implies; plus determinism (re-import yields a byte-identical seed segment), the two safety gates (`--force` clobber, `--allow-large`/`--max` bounds), and one fail-closed row per malformed-line class — every `throw` site in `parseRecord` and its two shared helpers, plus the duplicate-source-id check in `cmdImport`. Each pins the `malformedLine` code, a substring of the message naming the offending field (the classes share one code, so a code-only row would not notice one arm rerouting into another), and that the refusal leaves no freshly created `.tl/`. Two classes a field list might suggest do not exist: a missing and an ill-typed `title` share one throw and one message, as do a missing `id`, a non-string `id`, and a line that is not a JSON object at all. **Provenance instants** (ADR-0005 §deterministic timestamps) are covered twice over: one row per input class the field parser sees — absent, `null`, a number, an unparseable string, an array, a bool, an object, and a canonical instant — pinning which of them disclose, and one row per outcome `buildSeed` can then produce for a canonical one: a read surfaces it unchanged, the causality clamp moved it first, or the record's status admits no projection that would surface it at all (including the closed record whose `claim` op is written but superseded by its own `close`, ADR-0008), the latter two disclosed and all three asserting the instant a read actually returns. The survivor rows carry the weight there, since a deterministic fallback is byte-stable too and an absence of disclosures alone cannot tell an honoured source instant from an ignored one. The **granular resource bounds** (`cliImportBoundsTests`; `checkBounds`/`checkSeedSize`, ADR-0005) get their own suite: the per-field byte/count boundaries (at-bound passes, one over fails) with the machine `context` list, the collect-all `violationCount`, the no-`.tl/`-on-refusal ordering, the `--allow-large` verbatim arm (differential: an over-bound label count survives storage uncapped), the `--max`-raises-bytes / granular-net-stays-armed split, the parent-chain depth bound, the cycle-is-a-disclosure rule (cross-checked against `dep cycles`), and the derived-seed and pre-parse per-line backstops. The JSONL `notes` field lowers to one synthetic `noteAdd` journal entry (ADR-0027/0005) — a deterministic-stamp entry with a minted handle — pinned by a notes-bearing fixture record and its `note list` / `show --json` differential rows |
| Local reparenting | `ReparentPlan.ops_effect` proves that the planned wire operations leave only the requested parent edge for the child and preserve presence of every other edge kind and other children's edges. A new tag must be fresh at the target edge. `ReparentPlan.ops_eq_nil_iff` and `ReparentPlan.isNoop_iff_ops_eq_nil` prove that the plan and acknowledgment are a no-op exactly when the child already has only that parent. A coordinated two-process test checks that both writes succeed and the second replaces the first under the mutation lock. A later replica merge can still introduce another parent. |
| Transaction record assembly | `assembleRecords_order` proves that successful assembly preserves all planned operations in order and uses the matching prefix of minted stamps. Store tests check that a short budget refuses before the segment or clock changes. |
| HLC clock implementation | clock-file parse/render, the local-event update rule, backward-clock and overflow cases, and the recovery branches — present-clock floor by the own-segment max (monotonicity + crash/`init`-zero recovery), absent-clock reseed from `max(all within-window segments, now())` (a one-time recovery seed); pure last-writer-wins across transport (a within-window foreign op may win; no fold-time observe-remote causal merge), corrupt-clock fail-closed (0007). The **skew window** (ADR-0007): a FOREIGN op dated beyond `now + 24h` (UTC epoch ms, so DST-immune; 24h tolerates a local-time-as-UTC misconfig) is deferred from the fold *and* from the reseed max (own segment exempt; own-id-unknown defers nothing), so a future-dated HLC can neither win LWW nor inflate the clock toward saturation; it folds once wall-clock passes it (eventually consistent), and `doctor`'s `clockSkew` check warns with the real lead. Covered: deterministic defer/fold/own-exempt + maxHlc exclusion + own-unknown + refused-suppresses-deferred (`Tests/StoreTests.lean`), the reseed-no-inflation case, the read + write disclosures, and the doctor warning (`Tests/CliTests.lean`). Convergence-safety of deferral (admission monotone-in-`now` ⇒ eventual; past-threshold the filter is the identity, composing with `fold_eq_of_mem_iff` ⇒ replicas converge) is **proved** in `Tl/Clock/Skew.lean` + `Tl/Clock/SkewConverge.lean` (`#print axioms`-clean — standard allowances only), about the exact `admittedB` predicate the fold branches on; holds for any window and regardless of clock accuracy. Real durable monotonic persistence remains Trusted below |
| SHA-256 / id mint | NIST CAVP short-message vectors + padding-boundary lengths (0/1/55/56/63/64/65 bytes, multi-block) + one worked end-to-end `(replica, hlc, nonce)` → digest → leftmost-80-bits → 16-char-id vector (0018); import-path vectors ride the differential fixtures (0005) |
| native shim (fsync, no-follow open, fd lock, entropy) | per-branch tests: symlink refusal at final and intermediate components, `O_EXCL` collision, append+sync round-trips, lock contention, hostile fixtures at the Store layer (0019/0015). The **durability barrier** is one mechanism shared by the product and release paths, and its policy — retry an interrupted attempt, fall back only on a named "this filesystem does not implement that" (`ENOTSUP`/`EOPNOTSUPP`, `EINVAL`, `ENOTTY`), propagate every other errno — is covered by scripted-fault rows for each of those branches on both platform shapes, since no filesystem produces `EINTR`/`EIO`/`ENOSPC` on request (`Tests/SysTests.lean`). A shape observation shares the production selector, so accidentally compiling Darwin without `F_FULLFSYNC` cannot hide behind plain `fsync` also reporting `fullBarrier`; the scripted probe decodes through the shipped strength function rather than a test copy (`Tests/SyncBarrierProbe.lean`). The product policy (`syncBestEffort`: accept either barrier, propagate operational failure — ADR-0015 §2) is then exercised through public Store write seams: `ENOSPC`/`EIO`, a segment already visible when the later clock barrier fails, and temporary-file cleanup, alongside direct rows for the four teaching messages (`Tests/StoreTests.lean`) |
| encoding order-preservation | the kernel proves the LWW/OR-Set order over the *decoded* `(hlc, replica, nonce)` integer triple (`Tl.Crdt.Stamp`) and delegates to the shell that the canonical wire strings (16-hex / 13 / 26 Crockford chars) compare bytewise/lexicographically in the *same* order — the linchpin that ties the proved kernel order to the on-disk bytes. Covered: all pairs of seeded + crafted near-tie triples (`Tests/CrossTests.lean`); the compiled-kernel-vs-spec property cross-check rides the same file, where every sampled property carries the kind of evidence its sample is — `proved` naming the statement as a `Name` resolved at elaboration, `tested` for this delegation, `observed` for which branch ran — and that registry is checked against ADR-0004's `tl:cross-evidence` block in both directions, so a retired theorem, a dropped property, or a corpus narrowed below the dimensions ADR-0004 names fails rather than leaving a claim standing (0007/0008, 0004) |
| CLI contract | exit codes, JSON envelope (`schemaVersion`/`ok`/`data`\|`error`), command dispatch, the verb→delta mapping (0008). The notes journal verbs (`note add`/`note list`/`note remove`, ADR-0027) are covered end-to-end in `Tests/CliTests.lean`: the add echo (the `{id, tag, time, actor, text}` entry object), the oldest-first list with `show --json` parity, prefix-handle removal carrying the no-secure-deletion disclosure, `--all` removed-placeholders (text hidden), the canonical-tag `<note-id>` fallback, a handle-collision refusal listing the colliding tags, and the retired `update --notes`/`--append-notes` usage errors that teach `tl note add`. The shared read-filter facet algebra (`Tl/Cli/Commands/Lists.lean`) is the exception in this row: it is a pure total fold, so it is **proved** rather than sampled. One characterization carries it — `applyFacets_eq_filter`: the fold is exactly a `List.filter` by the conjunction of every *active* facet's predicate. ADR-0020's "different facets compose with AND" and the `ListFacet` reading that an absent/empty flag is a no-op rather than a false-matching filter are then corollaries (`mem_applyFacets_iff`; `applyFacets_eq_self_of_inactive` at list-identity strength, instantiated at `ready`'s own facet pair by `applyFacets_readyFacets_nil`), as are order and multiplicity preservation (`applyFacets_sublist` — the characterization is what additionally rules out a fold that dropped duplicate survivors, which the sublist law alone permits) and independence from the facet list's order (`applyFacets_of_perm`). The other half of the composition rule, how a *repeated* facet composes with itself, is `labelFacet_pred_eq_true_iff` (AND, exact membership — an issue carries many labels) and `assigneeFacet_pred_eq_true_iff` (OR over the single held value, with `assigneeFacet_pred_unassigned` for the unassigned case), with `labelFacet_active_iff`/`assigneeFacet_active_iff` as the dual that a *supplied* flag is in play at all, and `mem_readyFacets_iff` composing the pair into one statement; the list-only `--status`/`--priority` facets are inline literals in `cmdList` and stay sampled. The cross-layer bound is stated at the named expression `cmdReady` evaluates (`readyRanked`), not at a copy of its derivation, and it is a characterization rather than a one-way bound: `mem_readyRanked_iff` says a row is on the queue exactly when the kernel calls it ready and every supplied facet accepts it, which rules out under-reporting as well as over-reporting — the narrowing laws alone are all satisfied by a queue that returned nothing. `readyRanked_cannot_widen` is its forward half, composing the fold laws with the kernel bridge `State.readyFast_eq` so no facet can surface a row outside the proved `ready` set (`readyFacets_isReady` reads it through `mem_ready_iff`); `readyRanked_sorted` carries `ready_sorted` through the filter so the survivors are still ranked. `--limit` is inside the perimeter too: the cap is the named `readyPage`, and `readyPage_prefix` makes `items` a prefix of that filtered ranked list whose length is `count` — including the uncapped `--limit 0` branch, which a bare `take` law does not reach — and `readyPage_length` pins how long that prefix is, so the pair says exactly "uncapped, or the first `limit` rows": the prefix law alone is satisfied by an empty page, and the length law alone by the *bottom* `limit` rows. `mem_readyPage_ready` and `readyPage_sorted` carry the bound and the ranking to the rendered page. `facetsBypassGate_eq_true_iff` pins the closed-gate stand-down to an *active* bypassing facet — which `labelFacet_no_bypass`/`assigneeFacet_no_bypass` discharge per facet, so sharing the two with `list` (the only surface that consults the gate, and one whose facet list holds five more of its own) cannot introduce a bypass; `readyFacets_bypassGate_false` is the corollary at `ready`'s pair. The bound needs the view's `rollup` to be the batched rollup of the view's own state; that is a property of the single pure constructor production builds through (`View.ofLoaded` / `View.rollup_ofLoaded`, with `View.issueData_ofLoaded` for the indexed field the facet predicates read), so `readyRanked_cannot_widen_ofLoaded` states the bound with its hypothesis discharged. `View` keeps a public structure constructor — the test suite builds views field-by-field — so "one constructor" is a property of the production call graph, not of the type. The `cliReadyFacetTests`/`cliListFacetComposeTests` rows remain as end-to-end wiring checks over the compiled binary — that the flags reach these functions at all — and `readyRankedTests` pins the compiled `readyRanked`/`View.ofLoaded` in-process, neither being the evidence for the algebra |
| ref sync transport | **Built + tested** (`Tests/SyncTests.lean`, `Tests/CliTests.lean`): `refs/tl/log` plumbing (read/write, CAS, parent-chaining, byte-faithful non-UTF-8 blob round-trip), the complete-line union merge, the local-first worktree leg (`syncLocal` — publish the own segment with CAS-retry and no churn commit, absorb siblings via atomic rename, recover missing own-replica lines by locked append), and the **read-time refresh** (`refreshFromRef` — an O(1) ref-OID trigger against the `.tl/local/ref-mark` that materializes a sibling's published change before a fold; best-effort, lock-free on an unchanged tip, with materialization and marker publication serialized per worktree, degrading on a read-only FS without ever failing the read). Covered branches: no-ref skip, moved-materialize, unchanged-skip, read-only degrade, and a read absorbing a sibling end-to-end; proven with two linked worktrees sharing one ref (0001/0016). The **remote leg** (`syncRemote`, ADR-0001 §5) is also built + tested: remote resolution (`tl.remote`/branch-upstream/`origin`, detached-HEAD), `fetch → union → push` with a merge commit parented on both tips (fast-forward), non-fast-forward rejection detection, retry-once-then-`push-rejected`, and `no-upstream` (reported, not fatal). Covered against a bare remote: push-to-fresh, a second clone pulling, converged no-op, divergence recovery (fetch+union+re-push), the single non-fast-forward `pushRefLog` rejection signal, the retry-exhaustion `push-rejected` *throw* (an injected push that signals non-fast-forward on every attempt drives `reconcileRemote` through both attempts to its fuel-0 arm — the real fetch/union/CAS legs still run — asserting the `push-rejected` code, exit 10, and the "moved during the push … run `tl sync` again" message), and that a hook/policy decline is not misreported as `push-rejected` (`Tests/SyncTests.lean`). **Auto-sync** (ADR-0021) is built + tested: a write verb publishes the own segment into `refs/tl/log` after `transact` when `tl.autosync` is on (best-effort — a publish failure is a non-fatal `notes` entry, never failing the write; off by default, on for a linked worktree at `init`), and every write first absorbs the ref *before* its guards (the pre-transact local absorb, ADR-0016 write-path freshness — a directed write by id is never staler than a read). Covered: off/on/publish-failure-disclosed/no-git, and a directed close finding a sibling-only task (`Tests/CliTests.lean`) |
| "superseded by …" signal | the outcome verdict is kernel-derived: the CLI branches on the decidable `claimWonB` (`Tl/Kernel/Claim.lean`) — a claim holds iff BOTH the `status` and `assignee` winning entries are its exact stamped writes (the assignee alone would misreport a concurrent close as a win). `tl claim`'s echo stays binary won/superseded; the `ended` reading is `show`-only, on both its surfaces (the JSON claim block and the human `claim:` provenance entry, one derivation — parity): `won` for the actor's *current* claim (a same-actor cross-replica re-claim is not a loss); `ended` when the claim ran its course by the claimant's own successor write with no lost race underneath — three conditions checked only off the won path: no `status`/`assignee` write the claimant did not author — a foreign `claim`/`close`/`reopen`/`create` (the ops that touch either register) — is stamped above the surfaced own claim (a *contest scan* of the op log, because a register winner cannot carry contest history — the claimant's own later close or reopen buries a losing write, claim *or* close alike), the winning status write is the claimant's, and the assignee winner is the claimant's value or a clear the claimant authored; `superseded` otherwise. Authorship is the envelope `actor` **only** (one predicate; the contest scan is its negation) — an actor-less op, or an absent origin under compaction, is unattributable ⇒ conservative `superseded`; the replica id is not an authorship proxy (the shared-replica footgun), so even an actor-less *own* close reads `superseded`, the honest "can't prove it was you" reading (own ops carrying the actor — the `TL_ACTOR` convention — read `ended`). What stays shell and replica-relative is *which* claim is this replica's latest own `claim` op (0013). Covered: a foreign claim at a later HLC supersedes the local one; a foreign close outstamping a fresh claim supersedes it; the partial win (assignee kept, status lost) reads superseded through both `claim` and `show` with an explanatory, per-status self-consistent human line; own-close and own-reopen endings (own actor present) read `ended` (JSON block + pinned human `claim: ended` line); the masking repros — a foreign claim buried under the claimant's own later close *and* under an own reopen, a foreign *close* buried under the claimant's own reopen, and an actor-less foreign claim above the own claim — stay superseded, as do another actor's close on a shared replica and an actor-less own close; the same actor's cross-replica re-claim reads `won` and its own close afterwards `ended`; a nil-claim issue emits neither surface; the `opAuthoredByOwn` / `stampAuthoredByOwn` branches (envelope-actor / actor-less / foreign / absent) are unit-pinned; an exhaustive pin holds the outcome set to exactly {won, ended, superseded} (`Tests/CliTests.lean`). **Close-side mirror** (same discipline, CLI-only — value semantics need no kernel predicate): `tl close`'s `--json` carries an additive `close: {outcome, resolution}` block, `outcome` = `won` iff terminal *as requested* (winning `closeResolution` == requested, and for `--as duplicate` the winning `duplicate-of` == requested), else `superseded` — so a concurrent foreign close with a different resolution that outstamps the local write reads `superseded` (naming the winner), never "Closed as `<losing-resolution>`"; human and JSON agree; typed `CloseOutcome` at the wire boundary; additive field ⇒ no `schemaVersion` bump. Covered: a different-resolution foreign close (terminal, superseded, winner named), the duplicate-target mismatch, the not-closed reopen supersession, and a clean close (`won`) (`Tests/CliTests.lean`) |
| performance scaling | **Built + tested** (`Tests/PerfTests.lean`): every covered command path (cold batched fold, warm cached materialize, ready queue, cycle-diagnostics SCC machinery, provenance map, sync line-union) uses a ×4 scaling ratio in CI. The batched rollup compares nested diamonds at two depths to catch repeated descent on memo misses. Native `String` equality and order both route through core comparators. The cold fold is near-linear: `Tl.Kernel.foldFast` builds each component map by batched canonical construction (mergeSort + adjacent collapse, O(N log N)) and is proved equal to the per-op `fold` (`foldFast_eq_fold`), so it ships on the cache-miss path with every fold theorem intact; the ready queue merge-sorts cached keys, and the cycle diagnostics run the checked-certificate Tarjan path (near-linear machinery, ratio-asserted on an acyclic fixture *and* a giant-SCC blocks ring; the certificate-accepted branch is itself test-pinned). The OR-Set `presentElements` view scan is near-linear on any log, tombstone-heavy included. Two sorted merge-joins implement the scan: the *cross-element* tombstone probe co-traverses the add map and the per-element tombstone map (`AssocList.zipLookup`, O(#adds + #removed)), and the *within-element* liveness test co-traverses one entry's tag list against its own tombstone set (`AssocList.anyNotIn`, O(#tags + #tombstones)). Each ships with a proved reference bridge to its per-`find`/per-tag form (`presentElements_eq_ref`, `entryLive_eq_ref`), so the enumeration and journal-liveness theorems transfer unchanged, and each is ratio-pinned by a fixture that fails against a quadratic implementation — a cross-element one (`tombstoneOps`, n edges with n/2 removed) and a within-element one (`repeatReAddOps`, one edge re-added and removed n times). The one accepted superlinear residual is SCC witness *grouping*, Θ(cyclic-nodes × cycle-components) — zero on healthy graphs, quadratic only when the cyclic set shatters into many components; an explicitly accepted cost compromise per the ADR-0023 discipline, not open work. The full diagnostics command path stays pinned by an explicit absolute-ceiling row (a backstop over that accepted residual) rather than a ratio. The human tree render shares nodes (a multi-parent diamond expands once; later encounters and re-encountered roots are marked; a parent cycle keeps its distinct "↺" marker) — pinned by the diamond, cycle, and shared-root fixtures (`Tests/CliTests.lean`) |
| materialization fold cache | **Built + tested** (`Tests/CacheTests.lean`, 0022): `.tl/local/cache` holds the folded `State` keyed per segment on `(byteLen, checksum(prefix), lineCount, refused, deferredLines)` (the checksum is the non-crypto `ByteArray.hash`, not a security digest); valid ⇒ reads/writes fold only appended suffixes plus newly-admissible skew-deferred lines on top (anchored on the **proved** `fold_append` + `fold_perm`/`fold_eq_of_mem_iff`; `AMap.ofAscList?` re-establishes canonical sortedness on decode, with `ascending_of_sorted` proving an encode is never rejected); anything stale/absent/corrupt/**wrong-version** (`cacheVersion`, is bumped for any change to per-line classification, `WireOp.toOp`, or kernel `apply`/`merge`) rebuilds from the segments, never repairs — including *value* corruption: the file is a non-crypto checksum line (`ByteArray.hash`; the cache is a discardable rot-check, not a security surface — tampering is the segments' trust domain, ADR-0014) over its payload, so a shape-preserving flipped digit rebuilds too. Full materialization recomputes disclosures from live records. For clean reads, `list` and `ready` can reuse a checksummed projection in `.tl/local/cache.listing` after checking complete segment contents, owner, versions, skew window and clock (ADR-0022 §5). **Proved** for the in-memory projection: `listingState_issueData` characterizes every lookup, `listingState_effectiveStatus` preserves rollup and `listingState_ready` preserves the entire ordered queue at every time. Snapshot serialization, provenance and activity timestamps are tested in `Tests/CacheTests.lean`. Covered: codec round-trip + one fail-closed row per corrupt-input shape (incl. checksum-caught value flips); every validity branch with the path taken observed directly (a marker poisoned into the cache survives iff the cache was used) — unchanged/append/new-segment/shrink/same-length-rewrite/suffix-refusal/refused-at-snapshot/deferral-admission/backwards-clock/skew-off; a seeded property pinning `materializeCached ≡ materialize` across random prefix splits and `now` advances; file lifecycle (transact warms it, corrupt caches heal on persisted reads, doctor's `persist := false` mutates nothing, `--skip-bad` bypasses, symlinked cache names refused on read and replaced—not followed—on write) |

## Trusted (carried assumptions)

This section is the home for carried assumptions — properties relied on
but neither proved in-kernel nor fully testable (AGENTS.md tier 3). Any such
property must be listed here explicitly, never relied on silently. Current
entries: verifier-bootstrap integrity — protected review ensures
`Verify/Main.lean`, `Verify/Launcher.lean`, and the CI invocation execute the
reviewed checks and do not deliberately forge the public completion verdict; a
process cannot authenticate which of its own initializers printed an in-band
string, so the verdict detects accidental early exits rather than
self-authenticating the gate. Review does not carry the wiring: an
observation and the loaded environment it is built from each carry their audited
scope in their *type*, so passing one scope's evidence as another's — the
mistake that would leave an environment uninspected under a name saying it was
inspected — does not compile. What review does carry is the registry those types
are read against, the roots and source directories each scope owns; a mismatch
there is reported by the module arms rather than passed over (ADR-0026); replica-id uniqueness (scoped: holds absent a sub-git byte-copy
of `.tl/local/` — `cp -r`, an image snapshot, a CI cache; the nonce keeps LWW
total even then, so this guards segment-ownership, not convergence, ADR-0007;
minting draws from the ADR-0019 shim's OS CSPRNG). Snapshot uniqueness
relies on the filesystem enumerating each directory entry once and on the
Git tree parser's duplicate-name check. Manual replica-file repair assumes
local writers are stopped (ADR-0016 §3).
The deterministic import replica-id is explicitly scoped out of live
replica ownership and used only for one-shot seed logs (ADR-0005);
import issue-ID uniqueness assumes distinct inputs do not collide in the 80-bit SHA-256 prefix. The source namespace encoding is proved injective. Native issue-id uniqueness (negligible ~4e-13 birthday collision at 80-bit
SHA-256, sibling to the above, ADR-0007); nonce uniqueness within a `(HLC, replica-id)` (128-bit CSPRNG, negligible collision in that tiny space, ADR-0007) — equivalently, per-op `Stamp` (OR-Set add-tag) uniqueness: issue-id derivation hashes the stamp, and add-wins *distinctness* (two concurrent adds of one element staying distinct live tags) rests on it (`Tl/Crdt/OrSet.lean`); it backs no frame lemma — tombstones are element-scoped, so the `unrelate` case is proved unconditionally; HLC monotonic persistence (its recovery path is pinned so a reseed cannot break it: an absent clock file reseeds, under the mutation lock, from `max(max HLC over all local segments, now())`, a corrupt one fails closed — ADR-0007) — and the read-time skew window (ADR-0007) rests on this same system-clock assumption for its *timeliness* (how promptly a future-dated foreign op becomes visible), but **not** for convergence, which is clock-independent: deferral is monotone in `now`, so every replica converges as its clock advances regardless of the clock's accuracy;
git ref transport (`tl sync` moves the `refs/tl/log` bytes; force-push/amend of the user's branches cannot drop log ops, because the log lives in its own ref, not the user's commits,
ADR-0001; inherited repository-routing, config-injection, and
config-relocation variables — `GIT_DIR`, the `GIT_CONFIG_*` family,
`XDG_CONFIG_HOME` — are scrubbed from every spawn, so they cannot repoint the
transport at another repository, ADR-0012/ADR-0014 T7. **Two variables are
trusted and can still repoint it:** `PATH`/`GIT_EXEC_PATH` choose the git
binary itself, and `HOME` — which `tl` cannot unset without breaking
`~/.gitconfig`, `~/.git-credentials`, and `~/.ssh` — can send a push to another
repository two ways: a `url.*.insteadOf`/`pushInsteadOf` rewrite, or wholesale
injection of the remote configuration itself (`tl.remote`,
`branch.<b>.remote`, `remote.<n>.url`/`pushurl`). Neither requires the other: a
`HOME`-only override suffices, so this is a carried assumption, not a corollary
of the trusted-binary one. It is disclosed rather than prevented — `tl
doctor`'s `gitRouting` check reports both a push-URL rewrite (raw target vs
`remote get-url --push --all`) and any push-destination key sourced from the
global scope (`externalPushConfig`) — and it misplaces the log
without losing it: the local segments survive and a later clean sync publishes
them);
release-command Git configuration: `runGit` and `succeededGit` in
`release/Process.lean` apply the same bounded ADR-0012 scrub to stamping,
tracked-file lint and tap publication. Real alternate-repository/worktree/index
fixtures and subprocess observations cover that boundary. `HOME`, `PATH`,
`GIT_EXEC_PATH`, credential/transport variables and repository configuration
remain trusted; the scrub is not a sandbox against a redirected tool or a
HOME-relative config rewrite. The product's `doctor` disclosure is not run
by these release commands;
fold-cache checksum adequacy (ADR-0022): cache validity concludes "the live
segment still carries the cached prefix byte-for-byte" from core's
non-crypto `ByteArray.hash`, and the cache file's own checksum line guards
its values the same way — the cache carries no crypto assumption, only that
an *accidental* corruption colliding the hash is negligible; adversarially
it is moot inside `.tl/` (anyone who can rewrite a segment is already a
trusted writer, and the cache is a discardable rot-check, not a security
surface, ADR-0014); worst case is bounded — a wrong *cache*, never wrong
log bytes, discarded by any later rebuild;
clocks/IDs/actor entering as data — each discharged by a test or trusted by
construction when implementation begins;
**release authorization and the publication channels** (ADR-0006;
[release-prerequisites.md](release-prerequisites.md)) — the release pipeline
rests on state configured outside this repository, which no gate here creates
and only some of which a gate here can read. Writing `environment: release` in
a workflow does not make the environment exist or protect it, and declaring
trusted publishing in a comment does not register it with npm. *Which* state
applies is derived from the channels `release/plan.json` enables, so a channel
that is switched off carries no assumption here: it has nothing it is supposed
to have. For the channels v0.1.0 enables, the audit runs before anything is
signed and verifies what it can — that the repository is public, that the
`release` environment exists and carries protection rules where its token may
read them, and that the `v*` tag ruleset is configured. It inspects the actual
rule types rather than counting them — a required-reviewers rule with somebody
in it, a deployment policy whose tag patterns cover `v*`, and a tag ruleset that
is actively enforced and carries a creation restriction — because a count is
satisfied by a wait timer or an unrelated branch rule. One thing it cannot
see is carried here rather than assumed silently: that the required reviewer
is somebody other than whoever pushes the tag (the API exposes who may approve,
not who will push, and on a single-maintainer repository the two coincide).
Two more become live only with the channels that need them, and are recorded
here so enabling a channel is not also a silent widening of what is trusted:
that each npm package's trusted publisher names this repository, this workflow
and this environment, with no classic token still able to publish; and that
`HOMEBREW_TAP_TOKEN` grants write access to the tap and nothing more, and that
`HOMEBREW_TAP_SIGNING_KEY`, the tap signer's private key, is held only in the
release environment and by whoever publishes by hand. The npm
ones have no public API; a secret's scope is not readable from a workflow. Each is a *live*
assumption — protection rules and trusted publishers can be reconfigured
without any commit here — so the audit is re-run before every release and after
any permission change, not once. An audit that cannot reach the API reports the
row as *unchecked* rather than as absent, because the two call for opposite
responses: the npm, Homebrew-tap and tag-ruleset rows separate a 404 from any
other status, so an unreachable registry or a 5xx on a ruleset never reads as a
prerequisite nobody created. A channel `release/plan.json` defers produces
neither answer — its rows are *deferred*, in their own class, and never
contribute to the verdict. **An unchecked row does not stop the release**, and
that is a deliberate gap rather than a property: several rows are permanently
unchecked because no API exposes them, so failing on `unchecked` would fail
every run. The consequence is that a transient outage silently demotes a
verified prerequisite to a carried assumption for that release, and nothing
distinguishes "could not check it this time" from "cannot be checked at all".
Recorded here rather than papered over; closing it means giving the two a
separate class, the way a deferred channel got one. What follows if an assumption fails is bounded and stated: without the environment protections, anyone able to create a `v*` tag
can make this workflow sign, with an identity every verifier accepts, whatever
commit that tag points at; the ancestry check in the `sign` job is a backstop
that sees what the tag points at and never who pushed it.

**Release evidence writes** use a native directory capability (ADR-0028).
The caller supplies an explicit `--output-dir` base, defaulting to the working
directory, and a sealed non-empty list of validated relative components. The
native primitive follows the operator's spelling of the base, verifies it
belongs to the effective uid, and walks beneath its held descriptor with
no-follow and ownership checks. It does not split path strings; an ancestor
rename cannot redirect the write. The predictable staging sibling is created
exclusively and cleaned up only if this invocation created it. Typed outcomes
distinguish pre-commit failure and cleanup disposition from a committed
replacement's file-sync strength and directory-sync status.

The release policy requires atomic visibility to later steps in the same run;
it does not promise power-loss durability after the run.
It accepts ordinary `fsync` when Darwin reports `F_FULLFSYNC` unsupported;
operational file-sync failures refuse before commit. A directory-sync error
after rename is reported as a durability observation on a committed write.
The barrier and fallback mechanism are shared with the product (ADR-0019),
whose policy accepts either barrier and propagates operational failures
(ADR-0015 §2).
Public-command and injected-fault tests cover hostile paths, both sync strengths,
write, close, rename, directory-sync and cleanup phases.

The carried assumption is that the base and accepted directories remain under
the operator's control throughout the write. Opening the base follows its
symlink spelling, including macOS `/var` and symlinked homes. A peer able to
mutate accepted directories can still interfere after their descriptors are
opened; the capability constrains traversal and does not isolate such peers.
This operator-named base differs from the product's `.tl` anchor (ADR-0015 §6).

**Published release evidence.**
[v0.1.0](https://github.com/DmitryKorolev/tl/releases/tag/v0.1.0) has signed
artifacts and [GitHub build-provenance attestation](https://github.com/DmitryKorolev/tl/attestations/51848037).
Its [release workflow](https://github.com/DmitryKorolev/tl/actions/runs/36825646578)
provides execution evidence for all four native builds, smoke tests and
dependency audits, protected approval, OIDC signing, and GitHub publication.
Independent verification covers the full downloaded asset set's signatures,
SHA-256 digests and signed manifest. Signature-enabled installer smoke checks
cover all three Supported targets; the Linux x86-64 check uses emulation.
Intel macOS is Best-effort, with native build and smoke coverage in the workflow.
npm and Homebrew remain deferred.

This evidence covers the successful GitHub distribution path. Binary-to-source
reproducibility and complete coverage of live-service failures remain outside
that claim. Local fixtures cover refusal paths, including missing or mismatched
release-tool handoffs. The typed workflow policy pins privileged step schemas
and argv, producer/output/consumer bindings, inherited shell and execution
order, and rejects unregistered secret consumers and output writers. Its parser
and subprocess tests establish local control flow; hosted OIDC and publication
are evidenced by the linked release run.

All three policy profiles enforce `tlrelease shell-inventory --root .`: the union of
tracked `.sh` paths and recognized shell shebangs must equal the three reviewed
adapters, each with exact `#!/bin/sh`, and unreadable candidates refuse. The native policy and workflow schemas, adapter action budgets and
public process tests own the release decisions and their evidence.

The shell policy carries one additional platform-scoped assumption. The pinned
inner Linux container can establish that no forbidden interpreter exists for
the Linux-exercised GitHub-only policy and adapter paths. It cannot establish
the same fact for an actual macOS-only branch of `install.sh`: hosted macOS has
absolute interpreter paths the job cannot remove. The npm launcher is not part
of this residual; its post-pack bytes and every injected platform/libc branch
run in the runtime-stripped container against a planted native executable.
The standalone verifier is not part of it either: its
`sha256sum`-versus-`shasum` fallback depends only on tool availability, both arms
run on Linux against reached-stub fixtures, and the real macOS `shasum` is an
explicitly permitted digest tool despite being implemented in Perl. The
criterion is actual Darwin-only reachability of a **forbidden** runtime, not
whether an adapter also runs on macOS.

The `hermetic-release` CI job is configured to collect that Linux evidence.
Local and CI runs share `tlrelease hermetic --root .`, whose native runner
owns preparation, the restricted Podman argv, and supervised completion.
Preparation uses a separate pinned Ubuntu builder with the actual Lake
configuration. Its configured package repositories and Lean toolchain download
remain trusted build inputs; this is not a reproducible-build claim. The
evidence container remains network-free. The shared native command runs locally under rootless Podman in a Linux VM,
executing the pinned linux/amd64 image; hosted CI is a separate check of
runner integration. Its pinned
inner image receives only a read-only checkout and separate writable scratch
and libc-observation mounts, with no network, container-engine socket, ambient
credentials, capabilities, or privilege gain. It proves the six forbidden
runtimes fail PATH lookup and are absent from the image filesystem, validates
the digest manifest and positive tool inventory, then runs the strict core
profile and the three retained-adapter suites. The npm-launcher suite uses
the launcher extracted from a real npm pack, checked against the tracked bytes,
and injected uname and
loader observations; the installer suite injects every supported platform
selection and the Rosetta observation; and the standalone verifier proves its
declared cosign and shasum collaborators were reached. The guarded Podman argv
is the authority statement. A versioned, digest-pinned static BusyBox fixture
is mounted read-only over the image's shell/utility executable, and `/lib` is
copied from the same pinned image into a writable observation mount. After the
policy runs, the launcher suite can remove the actual musl loader. It exercises
arm64-loader-only, arm64 glibc alongside musl, and neither-loader observations,
each with a platform package present and missing. The cases check uname
collaborator reachability and byte identity with the packed launcher; the suite
also checks that its shell is the static fixture (ADR-0028).
The job is regression evidence over the paths it
executes, not a sandbox against malicious protected-reviewed source.
The verifier's mode-000 unreadable-file row runs in the ordinary non-root
local suite; its existing uid-0 skip applies inside this mapped-root container.
Injected-platform installer tests exercise its branch bodies and
permitted-action contract, but the claim that
no unobserved Darwin-only installer branch invokes `/usr/bin/python3`,
`/usr/bin/ruby`, or another preinstalled interpreter remains protected-review
evidence, not a proved or hermetic fact.

This is intentionally scoped by ADR-0028's threat model. The release controls
are a regression boundary over protected-reviewed source, not a sandbox against
malicious code already admitted to an adapter. The hermetic run supplies
evidence against accidental forbidden-runtime growth on paths it executes; it
does not imply that every host-conditional branch ran.

**Certificate identity.** `tlrelease` parses the certificate SAN and accepts
exactly the configured repository, workflow path, a `refs/tags/` ref, and a tag
the release grammar accepts (`identityAccepts_iff`). It generates cosign's Go
RE2 expression from escaped literals and a fixed tag fragment. The carried
assumption is that **cosign interprets that expression according to documented
Go RE2 syntax**. Lean does not implement or verify RE2; real signature
verification supplies execution evidence for the generated expression's
accepting case. Rejection still depends on the carried RE2 assumption.

A user-facing claim the binary makes also enters here. `tl version` reporting
`clean build — commit X` asserts that the binary corresponds exactly to that
source commit, and nothing in the artifact can establish that: the stamp is
generated from git state before compilation, and reproducibility of the binary
payload — which would let a third party check binary-to-source correspondence —
remains the open item ADR-0006 records, with its boundary fixed there:
payload reproduces, evidence about a particular run does not and is not asked
to. What the claim rests on is the release workflow stamping
a clean checkout of the tagged commit and the Sigstore certificate identity
binding those artifacts to this workflow, so the honest reading is "this binary
was built by that workflow from that commit", not "these bytes are derivable
from that source". The binary deliberately has no `release` kind for the same
reason (ADR-0006): anyone can stamp a commit and build.

On the efficiency axis (ADR-0023/0024), the analogous tier-3 carried assumption is
**constant factors and the per-operation → wall-clock gap**: cache locality,
allocator behaviour, the constant in front of an `O(N)`, `Std.HashSet`/`HashMap`
amortized-O(1) (hash distribution, resizing), and per-syscall wall-clock are
neither proved nor pinned by the ratio tests (which bound growth, not absolutes).
For the shared reachability engine, `reachBFSgo_eq` proves the result
matches the list reference. Production and the work proof use a single traversal
parameterized by an expansion operation. The identity interpretation consumes
the successor entries in the discovery fold. The trace interpretation calls the
same operation and records its input nodes. `reachBFSgoTrace_succ` derives
the one-round trace equation from that traversal. For a duplicate-free seed,
`reachBFSgoTrace_flatten_nodup` proves that the expansion requests contain each
node at most once, so the shared discovery primitive consumes each requested
node's adjacency entries once. This counts source-level expansions and the
adjacency entries they supply. The compiled implementation and amortized hash
and allocation costs have the separate performance evidence described above.
`reachBFSgoWithTrace_result` proves that recording preserves the production
result.

The trust boundary and threat model (who may read/write, and the threats
accepted or carried) are recorded in ADR-0014. Its tier-3 carried
assumptions: git access-control is `tl`'s only access control (a CRDT cannot
reject a write, so any party git lets push the ref is a trusted writer; any
reader sees all state and history); supply-chain integrity rests on the
release/signing identity and the Lean TCB (reproducibility binds binary→source,
not source→correctness); and agent-side prompt-injection resistance is the
consuming harness's job — `tl` fences content in human output, sanitizes bytes,
bounds size, and discloses provenance (untrusted-ness is stated in the schema
docs and skill, ADR-0014/0020), but cannot guarantee an LLM resists fenced data.
One bounded residual under the import bounds net (ADR-0005/0014 T6): the granular
per-field bounds are measured *after* JSON parsing, and a single input line under
the pre-parse per-line byte cap (2 MiB) can still nest brackets deeply enough to
stress `Lean.Json.parse`'s recursion before any field bound applies. It is
gated by the same total-input and per-line size caps (a deeply-nested line is
still large), so it is not unbounded; the residual is the parser's recursion
depth within a bounded line — a carried limitation, not a discharged property.

Local filesystem (ADR-0015). `O_APPEND` / `FILE_APPEND_DATA` write-atomicity
and working advisory locks are assumed on the local filesystem, and `tl` assumes
the operator places `.tl/` where they hold. Three placements are
documented-unsupported and deliberately *not* detected (ADR-0015 §8): a network
filesystem (NFS/SMB/AFP/WebDAV/9p), where neither primitive is guaranteed; a
FUSE mount, where both are delegated to a userspace process; and a directory
driven by a file-sync agent (Dropbox, iCloud Drive, OneDrive), where the
filesystem is local but another process rewrites files between invocations —
including `.tl/local/replica`, which duplicates a replica id and breaks the
ADR-0007 uniqueness assumption. In all three, convergence still holds via the
per-op nonce; ownership, HLC monotonicity, and recent-write durability do not.
The remedy is a local clone plus `git push`, or `--dir` / `TL_DIR`. The Win32
bindings of these primitives (ADR-0015 §7) are unimplemented, so native Windows
is deferred and no artifact ships for it (ADR-0006); WSL is the Supported
Windows path.

What the durability barrier *reports* is tested on both platform shapes; what it
**means** is trusted, and there are two residuals. First, that the platform's
barrier is the barrier it claims: that `F_FULLFSYNC` reaches the medium, that
ordinary `fsync` reaches it on Linux, and that a filesystem answering `ENOTSUP`
is telling the truth rather than a device lying about a flush it did not perform
— none of which is observable from inside the process, on any platform. Second,
that the named unsupported set (`ENOTSUP`/`EOPNOTSUPP`, `EINVAL`, `ENOTTY`) is
the *complete* set of ways a filesystem says "I do not implement this": an
unlisted one is propagated as an operational failure — fail-closed, but it would be a refusal
on a placement that is actually fine, and only a filesystem that does this would
reveal it. The real-syscall success path is exercised on whatever filesystem
CI's temporary directory happens to use; the suite does not assume that
placement is local or that it provides any particular barrier. The compiled
platform selection is observed through the same selector production uses, but
the fall-back leg's *real* syscall arm and real device failures still have no CI
coverage: producing a genuinely full disk or a failing device under a real
`tl` command needs a fault-injecting filesystem. The scripted native mechanism
does cover those errno paths through the public Store write seams, including a
segment visible before the later clock barrier fails and cleanup of owned
temporary siblings, while direct mapping rows pin the four teaching messages.
Those tests establish product control flow and reporting, not the physical
meaning of a successful flush; that is the first carried residual above.

The TCB is: the Lean kernel (+ its checker), the file/JSONL I/O, git, and the
system clock. Nothing else.

Sync's boundary regression coverage includes ordinary and overlapping fetches,
ref movement after capture, private-ref cleanup, copied-replica convergence,
locked append recovery, clock advancement after recovery, versioned marker
migration, and inherited stdin/stdout/stderr pipes. The internal missing-line
selector has exact membership and append-union theorems in `Tl/Sync/Recovery`;
transport and persistence still belong to the tested shell. The product and release runners share the inherited-output-pipe regression
corpus. POSIX process-group signaling and scheduling remain OS assumptions: the timeout bounds waiting,
not containment of deliberately detached subprocesses.

The product's process-group cleanup deliberately uses the captured, unreaped
leader PID through the POSIX shim. The pinned Lean runtime's `takeStdin`
reconstruction loses the process-group flag; using `Child.kill` on that returned
handle therefore does not reliably signal the group. The shim reads no Lean
process-object layout. The PID accessor also needs a borrowed-argument
declaration matching its native implementation; the pinned public declaration
otherwise retains the child and its descriptors. Repeated process completion
checks descriptor retention. A shared process corpus checks the product workaround and
the release runner, which has no piped stdin and retains its original handle.
See the [pinned runtime implementation](https://github.com/leanprover/lean4/blob/v4.33.1/src/runtime/process.cpp).
