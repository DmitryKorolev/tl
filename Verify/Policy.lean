/- Project trust policy and landmark set, imported by the verifier so these
   declarations are themselves inside an inspected module.  Names use the
   unresolved syntax deliberately: loading this policy must not load or run
   the code that it is about to inspect. -/
import Lean
import Verify.Report

open Lean

namespace Tl.Verify

def allowedAxioms : Array Name :=
  #[`propext, `Classical.choice, `Quot.sound]

structure ImportPolicy where
  ordinaryPrefixes : Array Name
  mathlibModules : Array Name
  deriving Inhabited

def importPolicy : ImportPolicy := {
  ordinaryPrefixes := #[`Init, `Lean, `Std, `Batteries]
  mathlibModules := #[`Tl.Kernel.Path, `Tl.Kernel.Reach, `Tl.Kernel.ReachBFS]
}

def directImportAllowed (policy : ImportPolicy) (definingModule importedModule : Name)
    (importedIsProjectModule : Bool := false) : Bool :=
  importedIsProjectModule ||
    policy.ordinaryPrefixes.any (fun candidate =>
      Name.isPrefixOf candidate importedModule) ||
    (policy.mathlibModules.contains definingModule &&
      Name.isPrefixOf `Mathlib importedModule)

/-- The ADR-0009 findings for a scope, over stored import-graph rows
    `(module, that module's direct imports)`.  Pure so the violation branch is
    testable without a loaded environment: since the CI source greps were
    retired this is the only ADR-0009 enforcement left, and a traversal that
    silently stops reporting would leave every other check passing. -/
def importViolations (policy : ImportPolicy) (scope : String)
    (projectModules : Std.HashSet Name)
    (rows : Array (Name × Array Name)) : Array String := Id.run do
  let mut errors := #[]
  for (definingModule, importedModules) in rows do
    for importedModule in importedModules do
      unless directImportAllowed policy definingModule importedModule
          (projectModules.contains importedModule) do
        errors := errors.push s!"trust verification ({scope}): {definingModule} directly imports {importedModule}, outside the ADR-0009 dependency policy. Use Lean/Std/Batteries, route Mathlib proofs through an allowlisted reachability module, or amend ADR-0009 deliberately."
  return errors

def landmarkTheorems : Array Name := #[
  `Tl.Format.Slug.ne_displayId,
  `Tl.Cli.resolveToken_uniqueSlug,
  `Tl.Kernel.State.merge_comm,
  `Tl.Kernel.State.merge_assoc,
  `Tl.Kernel.State.merge_idem,
  `Tl.Kernel.fold_eq_of_mem_iff,
  `Tl.Kernel.fold_perm,
  `Tl.Kernel.fold_append,
  `Tl.Kernel.fold_append_self,
  `Tl.Store.replicaPass_entries,
  `Tl.Store.cacheValid_eq_scan,
  `Tl.Store.extraOps_eq_scan,
  `Tl.Store.quarantineIndex_contains,
  `Tl.Sync.quarantined_union,
  `Tl.Sync.quarantine_merge_comm,
  `Tl.Sync.quarantine_merge_assoc,
  `Tl.Sync.quarantine_merge_idem,
  `Tl.Sync.quarantine_survives_merge,
  `Tl.Sync.excludesDamage_after_merge,
  `Tl.Cli.ReparentPlan.ops_effect,
  `Tl.Cli.ReparentPlan.isNoop_iff_ops_eq_nil,
  `Tl.Cli.ReparentPlan.ops_eq_nil_iff,
  `Tl.Store.assembleRecords_order,
  `Tl.Store.committedEnd_prefix,
  `Tl.Store.completeLines_trim_append,
  `Tl.Sync.unionLines_mem_iff,
  `Tl.Sync.unionLines_comm,
  `Tl.Sync.unionLines_idem,
  `Tl.Sync.unionSegments_id_mem_iff,
  `Tl.Sync.unionSegments_ids_nodup,
  `Tl.Sync.unionSegments_mem_iff,
  `Tl.Sync.markedRefresh_contains_ref,
  `Tl.Import.SourceTag.decode_encode,
  `Tl.Import.noncePayload_injective,
  `Tl.Import.seedMetadata_lookup_reserved,
  `Tl.Import.reservedMetadataCollisions_mem_iff,
  `Tl.Import.missing_duplicate_target_omitted,
  `Tl.Import.present_duplicate_target_kept,
  `Tl.Import.distinctValues_nodup,
  `Tl.Import.distinctValues_mem_iff,
  `Tl.Import.distinctValues_sublist,
  `Tl.Import.claimHlc_lt_closeHlc,
  `Tl.Cli.provenanceOf_perm,
  `Tl.Cli.provenanceMap_perm,
  `Tl.Cli.statusClosedAt_present_iff,
  `Tl.Cli.Prov.claimedAt_eq_some_iff,
  `Tl.Cli.View.effStatus_ofLoaded,
  `Tl.Cli.listingState_issueData,
  `Tl.Cli.listingState_effectiveStatus,
  `Tl.Cli.listingState_ready,
  `Tl.Cli.View.blocked_ofLoaded,
  `Tl.Cli.View.deferred_ofLoaded,
  `Tl.Cli.canonicalParentE_ofLoaded,
  `Tl.Sync.unionSegments_comm,
  `Tl.Sync.unionSegments_idem,
  `Tl.Kernel.mem_ready_iff,
  `Tl.Kernel.State.readyLe_total,
  `Tl.Kernel.State.ready_sorted,
  `Tl.Kernel.liveness,
  `Tl.Kernel.deadlock_exists,
  `Tl.Kernel.State.reachBFSgoWithTrace_result,
  `Tl.Kernel.State.effStatusAllCount_result,
  `Tl.Kernel.State.effStatusAllCount_le_one,
  `Tl.Kernel.State.reachBFSgoTrace_succ,
  `Tl.Kernel.State.reachBFSgoTrace_flatten_nodup,
  `Tl.Kernel.onCycle_kindSucc_iff,
  `Tl.Kernel.onCycle_precSucc_iff,
  `Tl.Kernel.State.sccWitnesses_same_witness_iff,
  `Tl.Kernel.effectiveStatus_epic,
  `Tl.Kernel.State.effStatusAux_epic_zero_ne_done,
  `Tl.Kernel.invariant_apply,
  `Tl.Kernel.close_cancel_monotone,
  `Tl.Kernel.effectiveStatus_metaSet,
  `Tl.Kernel.effectiveStatus_labelAdd,
  `Tl.Kernel.le_apply,
  `Tl.Kernel.fold_le_of_subset,
  `Tl.Kernel.apply_idem,
  `Tl.Kernel.ready_time_mono,
  `Tl.Kernel.mem_why_iff,
  `Tl.Kernel.State.mem_whyLinks,
  `Tl.Kernel.State.mem_whyWorkH_iff,
  `Tl.Kernel.State.whyWork_nodup,
  `Tl.Kernel.State.mem_unblocks_iff,
  `Tl.Kernel.claimWonB_iff,
  `Tl.Kernel.claimWon_merge_iff,
  `Tl.Clock.Skew.skew_converges,
  `Tl.Kernel.foldFast_eq_fold,
  `Tl.Kernel.State.readyFast_eq,
  `Tl.Crdt.OrSet.presentElements_eq_ref,
  `Tl.Crdt.OrSet.entryLive_eq_ref,
  `Tl.Crdt.AssocList.ascending_of_sorted,
  `Tl.Cli.applyFacets_eq_filter,
  `Tl.Cli.mem_applyFacets_iff,
  `Tl.Cli.applyFacets_sublist,
  `Tl.Cli.readyFacets_cannot_widen,
  `Tl.Cli.readyRanked_cannot_widen,
  `Tl.Cli.mem_readyRanked_iff,
  -- The hypothesis-discharged forms, and the two `View.ofLoaded` bridges that
  -- discharge them. Without these, deleting the bridges would leave the
  -- hypothesis-bearing landmarks above intact while the docs/overview.md claim
  -- that production's own constructor satisfies them silently became an
  -- assumption.
  `Tl.Cli.mem_readyRanked_ofLoaded_iff,
  `Tl.Cli.readyRanked_cannot_widen_ofLoaded,
  `Tl.Cli.View.rollup_ofLoaded,
  `Tl.Cli.View.issueData_ofLoaded,
  `Tl.Cli.readyPage_prefix,
  `Tl.Cli.readyPage_length,
  `Tl.Cli.labelFacet_pred_eq_true_iff,
  `Tl.Cli.assigneeFacet_pred_eq_true_iff
]

def config : Config := { allowedAxioms }

end Tl.Verify
