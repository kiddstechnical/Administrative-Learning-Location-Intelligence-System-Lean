import ALLIS.AuthorizedAdoption.Types
import ALLIS.AuthorizedAdoption.CryptographicInterfaces
import ALLIS.AuthorizedAdoption.AuthorizationPredicates
import ALLIS.AuthorizedAdoption.AuthorizationPredicateChecks
import ALLIS.AuthorizedAdoption.StateAndReceiptSemantics
import ALLIS.AuthorizedAdoption.StateAndReceiptChecks
import ALLIS.AuthorizedAdoption.AuthorizedApplicationSemantics
import ALLIS.AuthorizedAdoption.Bootstrap
import ALLIS.AuthorizedAdoption.T12DA
import ALLIS.AuthorizedAdoption.NBBAndPublicationSemantics
import ALLIS.AuthorizedAdoption.T12DB
import ALLIS.AuthorizedAdoption.WorkerClaimSemantics
import ALLIS.AuthorizedAdoption.T12DC
import ALLIS.AuthorizedAdoption.TerminalizationSemantics
import ALLIS.AuthorizedAdoption.P12C09
import ALLIS.ConversationalAdmission.Types
import ALLIS.ConversationalAdmission.Semantics
import ALLIS.ConversationalAdmission.TChatA
import ALLIS.ConversationalAdmission.TChatB
import ALLIS.ConversationalAdmission.TChatC
import ALLIS.ConversationalAdmission.TChatD
import ALLIS.ConversationalAdmission.TChatE
import ALLIS.ConversationalAdmission.TChatF
import ALLIS.ConversationalAdmission
import ALLIS
import H384
import HilbertJcpSeparationR3
import ALLIS.Computational.HilbertFoundations
import ALLIS.ProductionClosure.Authority
import ALLIS.ProductionClosure.Conversation
import ALLIS.ProductionClosure.Storage
import ALLIS.ProductionClosure.Cutover
import ALLIS.Computational.CognitiveComposition
import ALLIS.ProductionClosure.Signing
import ALLIS.ProductionClosure.System
import ALLIS.Computational.DGM
import ALLIS.Computational.GBIM
import ALLIS.Computational.DualCortex
import ALLIS.Computational.GatewayLifecycle
import ALLIS.Computational.Comprehensive
import ALLIS.Computational.TensorComposition
import ALLISAuthorization
import CommonsProofs.HCommons
import CommonsProofs.Noninvertibility
import CommonsProofs.Orthogonality
import CommonsProofs
import ALLISConsolidated
import Handoff
import Evolution
import Geometry
import JointEvolution
import GaugeTransport
import Adaptive
import EpistemicBoundary
import IntegratedQualification
import RelationalInterval
import SourceBudget
import Regression
import CostModel
import Approximation
import EndToEnd
import Executable
import Certificate
import CachedCertificate
import TensorNetwork
import ALLISR16
import ALLIS.R16A.CivicBinding
import ALLISR16A
import ALLIS.R16B.StateCoordinates
import ALLISR16B
import ALLIS.R16C.PartialEvolution
import ALLISR16C
import ALLIS.R16D.ThresholdCognition
import ALLISR16D
import ALLIS.R16E.ExecutableThreshold
import ALLISR16E
import ALLIS.R16F.ExecutableReview
import ALLISR16F
import CommonsProofs.Basic

set_option maxErrors 2000

#print axioms ALLIS.AuthorizedAdoption.CE001_finish_claim_fails
#print axioms ALLIS.AuthorizedAdoption.CE001_is_valid
#print axioms ALLIS.AuthorizedAdoption.CE001_not_terminal_completed
#print axioms ALLIS.AuthorizedAdoption.CE001_not_terminal_rejected
#print axioms ALLIS.AuthorizedAdoption.CE001_remains_claimed
#print axioms ALLIS.AuthorizedAdoption.CE001_starts_claimed
#print axioms ALLIS.AuthorizedAdoption.P12C_09_counterexample_witness
#print axioms ALLIS.AuthorizedAdoption.P12C_09_terminal_totality_disproven
#print axioms ALLIS.AuthorizedAdoption.T12D_A_authorized_application_gating
#print axioms ALLIS.AuthorizedAdoption.T12D_A_target_safety_expansion
#print axioms ALLIS.AuthorizedAdoption.T12D_B_invalid_authorization_fail_closed
#print axioms ALLIS.AuthorizedAdoption.T12D_C_empty_spool_non_application
#print axioms ALLIS.AuthorizedAdoption.empty_claim_implies_no_authorized_apply
#print axioms ALLIS.AuthorizedAdoption.empty_incoming_implies_empty_claim
#print axioms ALLIS.AuthorizedAdoption.lean_bootstrap_arithmetic
#print axioms ALLIS.AuthorizedAdoption.lean_bootstrap_implication
#print axioms ALLIS.AuthorizedAdoption.nbb_validation_implies_valid_authorization
#print axioms ALLIS.AuthorizedAdoption.prior_spent_precludes_freshness
#print axioms ALLIS.AuthorizedAdoption.publish_implies_nbb_validation
#print axioms ALLIS.AuthorizedAdoption.required_envelope_implies_binding
#print axioms ALLIS.AuthorizedAdoption.reserve_success_implies_fresh
#print axioms ALLIS.AuthorizedAdoption.reserve_success_implies_spent
#print axioms ALLIS.AuthorizedAdoption.rreceipt_implies_authorization_id_binding
#print axioms ALLIS.AuthorizedAdoption.vevalbody_implies_benchmark_success
#print axioms ALLIS.AuthorizedAdoption.vevalbody_implies_compile_success
#print axioms ALLIS.AuthorizedAdoption.vevalbody_implies_source_binding
#print axioms ALLIS.AuthorizedAdoption.vtarget_implies_allowance
#print axioms ALLIS.AuthorizedAdoption.vtarget_implies_containment
#print axioms ALLIS.AuthorizedAdoption.vtime_implies_expiry_after_issue
#print axioms ALLIS.AuthorizedAdoption.vtime_implies_not_after_expiry
#print axioms ALLIS.AuthorizedAdoption.vtime_implies_not_before_issue
#print axioms ALLIS.Commons.inner_eq_zero_of_disjointSupport
#print axioms ALLIS.Commons.inner_nonneg
#print axioms ALLIS.Commons.inner_symm
#print axioms ALLIS.Commons.release_indistinguishable
#print axioms ALLIS.Computational.CognitiveComposition.absent_assembly_authority_denied
#print axioms ALLIS.Computational.CognitiveComposition.any_failed_stage_denies_assembly
#print axioms ALLIS.Computational.CognitiveComposition.assemble_result
#print axioms ALLIS.Computational.CognitiveComposition.assembled_exact_interactions
#print axioms ALLIS.Computational.CognitiveComposition.assembled_payloads_exact
#print axioms ALLIS.Computational.CognitiveComposition.assembly_all_stages
#print axioms ALLIS.Computational.CognitiveComposition.assembly_injective_on_success
#print axioms ALLIS.Computational.CognitiveComposition.assembly_not_jcp_authority
#print axioms ALLIS.Computational.CognitiveComposition.equal_payload_not_cross_request
#print axioms ALLIS.Computational.CognitiveComposition.stage_context_required
#print axioms ALLIS.Computational.CognitiveComposition.stage_exact_binding
#print axioms ALLIS.Computational.CognitiveComposition.stage_missing_use_authority
#print axioms ALLIS.Computational.CognitiveComposition.stage_unmatched_contract_denied
#print axioms ALLIS.Computational.CognitiveComposition.stage_unverified_reference_denied
#print axioms ALLIS.Computational.CognitiveComposition.stage_wrong_interaction_denied
#print axioms ALLIS.Computational.CognitiveComposition.stage_wrong_receipt_denied
#print axioms ALLIS.Computational.CognitiveComposition.stale_configuration_denied
#print axioms ALLIS.Computational.CognitiveComposition.unverified_identity_denied
#print axioms ALLIS.Computational.CognitiveComposition.wrong_assembly_binding_denied
#print axioms ALLIS.Computational.Comprehensive.adoption_clears_pending
#print axioms ALLIS.Computational.Comprehensive.adoption_closes_and_advances
#print axioms ALLIS.Computational.Comprehensive.adoption_preserves
#print axioms ALLIS.Computational.Comprehensive.belief_preserves
#print axioms ALLIS.Computational.Comprehensive.disabled_adoption_impossible
#print axioms ALLIS.Computational.Comprehensive.disabled_dgm_does_not_freeze_composition
#print axioms ALLIS.Computational.Comprehensive.evolution_preserves
#print axioms ALLIS.Computational.Comprehensive.gateway_governance_preserved
#print axioms ALLIS.Computational.Comprehensive.gateway_preserves
#print axioms ALLIS.Computational.Comprehensive.no_adoption_reuse_after_mixed
#print axioms ALLIS.Computational.Comprehensive.no_gateway_output_after_closed
#print axioms ALLIS.Computational.Comprehensive.no_revision_reuse_after_mixed
#print axioms ALLIS.Computational.Comprehensive.preserves_refl
#print axioms ALLIS.Computational.Comprehensive.preserves_trans
#print axioms ALLIS.Computational.Comprehensive.read_exact_current
#print axioms ALLIS.Computational.Comprehensive.revoked_belief_denied
#print axioms ALLIS.Computational.Comprehensive.stale_belief_write_denied
#print axioms ALLIS.Computational.Comprehensive.synthetic_admission_passes
#print axioms ALLIS.Computational.Comprehensive.synthetic_successful_transition
#print axioms ALLIS.Computational.Comprehensive.transition_preserves
#print axioms ALLIS.Computational.DGM.disabled_evolution_stutters
#print axioms ALLIS.Computational.DGM.disabled_transition_stutters
#print axioms ALLIS.Computational.DGM.evolution_no_reuse
#print axioms ALLIS.Computational.DGM.evolution_preserves_governance
#print axioms ALLIS.Computational.DGM.evolution_preserves_spent
#print axioms ALLIS.Computational.DGM.failed_connector_denies
#print axioms ALLIS.Computational.DGM.lower_score_denies
#print axioms ALLIS.Computational.DGM.missing_lean_denies
#print axioms ALLIS.Computational.DGM.spent_denies_adoption
#print axioms ALLIS.Computational.DGM.success_binds_evidence
#print axioms ALLIS.Computational.DGM.success_clears_pending
#print axioms ALLIS.Computational.DGM.success_epoch
#print axioms ALLIS.Computational.DGM.success_exact_content
#print axioms ALLIS.Computational.DGM.success_fresh
#print axioms ALLIS.Computational.DGM.success_original_application
#print axioms ALLIS.Computational.DGM.success_preserves_governance
#print axioms ALLIS.Computational.DGM.success_requires_dependencies
#print axioms ALLIS.Computational.DGM.success_requires_lean
#print axioms ALLIS.Computational.DGM.success_spends
#print axioms ALLIS.Computational.DGM.success_spent_exact
#print axioms ALLIS.Computational.DGM.success_target_safety
#print axioms ALLIS.Computational.DGM.transition_preserves_governance
#print axioms ALLIS.Computational.DGM.transition_preserves_spent
#print axioms ALLIS.Computational.DualCortex.both_paths_required
#print axioms ALLIS.Computational.DualCortex.exchange_fixed_iff
#print axioms ALLIS.Computational.DualCortex.exchange_injective
#print axioms ALLIS.Computational.DualCortex.exchange_naturality
#print axioms ALLIS.Computational.DualCortex.exchange_twice
#print axioms ALLIS.Computational.DualCortex.failed_assembly_denies_rejoin
#print axioms ALLIS.Computational.DualCortex.joined_exact_paths
#print axioms ALLIS.Computational.DualCortex.joined_requires_assembly
#print axioms ALLIS.Computational.DualCortex.missing_rejoin_authority_denied
#print axioms ALLIS.Computational.DualCortex.path_context_required
#print axioms ALLIS.Computational.DualCortex.path_exact_binding
#print axioms ALLIS.Computational.DualCortex.stale_configuration_denies_rejoin
#print axioms ALLIS.Computational.DualCortex.unqualified_transform_denied
#print axioms ALLIS.Computational.DualCortex.wrong_input_denied
#print axioms ALLIS.Computational.GBIM.accepted_append
#print axioms ALLIS.Computational.GBIM.admitted_exact_lineage
#print axioms ALLIS.Computational.GBIM.evidence_substitution_denied
#print axioms ALLIS.Computational.GBIM.independent_read_authority
#print axioms ALLIS.Computational.GBIM.no_immediate_revision_replay
#print axioms ALLIS.Computational.GBIM.no_replay_after_trace
#print axioms ALLIS.Computational.GBIM.read_exact_current
#print axioms ALLIS.Computational.GBIM.retracted_not_read
#print axioms ALLIS.Computational.GBIM.revoked_write_denied
#print axioms ALLIS.Computational.GBIM.stale_write_denied
#print axioms ALLIS.Computational.GBIM.step_key
#print axioms ALLIS.Computational.GBIM.step_length_monotone
#print axioms ALLIS.Computational.GBIM.step_retains_history
#print axioms ALLIS.Computational.GBIM.trace_key
#print axioms ALLIS.Computational.GBIM.trace_length_monotone
#print axioms ALLIS.Computational.GBIM.trace_retains_history
#print axioms ALLIS.Computational.GBIM.unauthorized_write_denied
#print axioms ALLIS.Computational.GBIM.ungrounded_denied
#print axioms ALLIS.Computational.GBIM.wrong_key_denied
#print axioms ALLIS.Computational.GBIM.wrong_predecessor_denied
#print axioms ALLIS.Computational.GBIM.wrong_revision_denied
#print axioms ALLIS.Computational.GatewayLifecycle.closed_no_output
#print axioms ALLIS.Computational.GatewayLifecycle.closed_step
#print axioms ALLIS.Computational.GatewayLifecycle.closed_trace
#print axioms ALLIS.Computational.GatewayLifecycle.emission_exact_receipt
#print axioms ALLIS.Computational.GatewayLifecycle.emit_attempt_closes
#print axioms ALLIS.Computational.GatewayLifecycle.emit_requires_evaluation
#print axioms ALLIS.Computational.GatewayLifecycle.emitted_live_and_authorized
#print axioms ALLIS.Computational.GatewayLifecycle.evaluate_from_staged
#print axioms ALLIS.Computational.GatewayLifecycle.evaluated_requires_policy
#print axioms ALLIS.Computational.GatewayLifecycle.evaluation_exact_binding
#print axioms ALLIS.Computational.GatewayLifecycle.failed_evaluation_closes
#print axioms ALLIS.Computational.GatewayLifecycle.governance_delegated
#print axioms ALLIS.Computational.GatewayLifecycle.invalidation_closes
#print axioms ALLIS.Computational.GatewayLifecycle.missing_emission_authority_denied
#print axioms ALLIS.Computational.GatewayLifecycle.missing_stage_authority_denied
#print axioms ALLIS.Computational.GatewayLifecycle.no_repeat_after_emit
#print axioms ALLIS.Computational.GatewayLifecycle.prepare_exact_identity
#print axioms ALLIS.Computational.GatewayLifecycle.prepare_requires_rejoin
#print axioms ALLIS.Computational.GatewayLifecycle.revoked_emission_denied
#print axioms ALLIS.Computational.GatewayLifecycle.stage_from_empty
#print axioms ALLIS.Computational.GatewayLifecycle.stale_evaluation_denied
#print axioms ALLIS.Computational.GatewayLifecycle.wrong_context_denied
#print axioms ALLIS.Computational.HilbertFoundations.carrier_complete
#print axioms ALLIS.Computational.HilbertFoundations.civic_private_labels_distinct
#print axioms ALLIS.Computational.HilbertFoundations.comparison_authority_denied
#print axioms ALLIS.Computational.HilbertFoundations.comparison_contract_required
#print axioms ALLIS.Computational.HilbertFoundations.comparison_mismatch_denied
#print axioms ALLIS.Computational.HilbertFoundations.comparison_result
#print axioms ALLIS.Computational.HilbertFoundations.comparison_semantics_denied
#print axioms ALLIS.Computational.HilbertFoundations.contextual_authority_required
#print axioms ALLIS.Computational.HilbertFoundations.fixture_equal_vectors_incompatible_contracts
#print axioms ALLIS.Computational.HilbertFoundations.fixture_qualification_not_authority
#print axioms ALLIS.Computational.HilbertFoundations.historical_geo_nonadmitted
#print axioms ALLIS.Computational.HilbertFoundations.historical_p_nonadmitted
#print axioms ALLIS.Computational.HilbertFoundations.historical_people_nonadmitted
#print axioms ALLIS.Computational.HilbertFoundations.jcp_authority_required
#print axioms ALLIS.Computational.HilbertFoundations.jcp_field_required
#print axioms ALLIS.Computational.HilbertFoundations.jcp_projection_required
#print axioms ALLIS.Computational.HilbertFoundations.missing_runtime_correspondence
#print axioms ALLIS.Computational.HilbertFoundations.missing_source_correspondence
#print axioms ALLIS.Computational.HilbertFoundations.normalization_idempotent
#print axioms ALLIS.Computational.HilbertFoundations.normalized_nonzero
#print axioms ALLIS.Computational.HilbertFoundations.normalized_set_not_submodule
#print axioms ALLIS.Computational.HilbertFoundations.persistence_authority_required
#print axioms ALLIS.Computational.HilbertFoundations.temporal_labels_distinct
#print axioms ALLIS.Computational.TensorComposition.cartesian_dimension
#print axioms ALLIS.Computational.TensorComposition.civic_dimension_hypothetical
#print axioms ALLIS.Computational.TensorComposition.civic_missing_authority
#print axioms ALLIS.Computational.TensorComposition.civic_people_context_denied
#print axioms ALLIS.Computational.TensorComposition.civic_protected_factor_denied
#print axioms ALLIS.Computational.TensorComposition.civic_runtime_correspondence_required
#print axioms ALLIS.Computational.TensorComposition.civic_success_requires_gate
#print axioms ALLIS.Computational.TensorComposition.composition_not_jcp_authority
#print axioms ALLIS.Computational.TensorComposition.composition_not_jcp_field
#print axioms ALLIS.Computational.TensorComposition.outer_add_left
#print axioms ALLIS.Computational.TensorComposition.outer_add_right
#print axioms ALLIS.Computational.TensorComposition.outer_inner_factorization
#print axioms ALLIS.Computational.TensorComposition.outer_scale_left
#print axioms ALLIS.Computational.TensorComposition.outer_scale_right
#print axioms ALLIS.Computational.TensorComposition.pair_add_left
#print axioms ALLIS.Computational.TensorComposition.pair_add_right
#print axioms ALLIS.Computational.TensorComposition.pair_dimension
#print axioms ALLIS.Computational.TensorComposition.pair_zero_left
#print axioms ALLIS.Computational.TensorComposition.pair_zero_right
#print axioms ALLIS.Computational.TensorComposition.tensor_not_cartesian_dimension
#print axioms ALLIS.Computational.TensorComposition.tensor_not_h384_dimension
#print axioms ALLIS.ConversationalAdmission.TCHAT_A_server_derived_authenticated_identity
#print axioms ALLIS.ConversationalAdmission.TCHAT_B_browser_identity_is_nonauthoritative
#print axioms ALLIS.ConversationalAdmission.TCHAT_C_canonical_scalar_user_id_not_invented
#print axioms ALLIS.ConversationalAdmission.TCHAT_D_distinct_authenticated_sessions_remain_identity_isolated
#print axioms ALLIS.ConversationalAdmission.TCHAT_E_ordinary_chat_does_not_create_governance_authority
#print axioms ALLIS.ConversationalAdmission.TCHAT_F_ordinary_chat_does_not_authorize_hpeople_secret_disclosure
#print axioms ALLIS.ConversationalAdmission.unauthenticated_request_not_admitted
#print axioms ALLIS.H384Candidate.coordinate_count
#print axioms ALLIS.H384Candidate.distance_is_norm_difference
#print axioms ALLIS.H384Candidate.finrank_eq_384
#print axioms ALLIS.H384Candidate.inner_eq_coordinate_sum
#print axioms ALLIS.H384Candidate.norm_sq_eq_coordinate_square_sum
#print axioms ALLIS.H384Candidate.norm_sq_is_inner
#print axioms ALLIS.H384Candidate.normalize_eq_self_of_normalized
#print axioms ALLIS.H384Candidate.normalize_idempotent_nonzero
#print axioms ALLIS.H384Candidate.normalize_nonzero_has_norm_one
#print axioms ALLIS.H384Candidate.normalize_zero
#print axioms ALLIS.H384Candidate.normalized_iff_norm_eq_one
#print axioms ALLIS.H384Candidate.zero_not_normalized
#print axioms ALLIS.HilbertJcpSeparation.absent_current_field_blocks_live_admission
#print axioms ALLIS.HilbertJcpSeparation.current_hgeo_not_admitted_to_jcp
#print axioms ALLIS.HilbertJcpSeparation.current_hp_not_admitted_to_jcp
#print axioms ALLIS.HilbertJcpSeparation.current_hpeople_not_admitted_to_jcp
#print axioms ALLIS.HilbertJcpSeparation.current_jcp_has_exactly_four_top_level_fields
#print axioms ALLIS.HilbertJcpSeparation.current_jcp_has_no_hilbert_tensor_or_spatial_field_names
#print axioms ALLIS.HilbertJcpSeparation.current_jcp_no_hilbert_admission
#print axioms ALLIS.HilbertJcpSeparation.happ_x_hgeo_static_admission_correspondence
#print axioms ALLIS.HilbertJcpSeparation.hp_is_not_hgeo
#print axioms ALLIS.HilbertJcpSeparation.hpeople_is_not_hgeo
#print axioms ALLIS.HilbertJcpSeparation.r10_static_hgeo_candidate_is_not_live_jcp_admission
#print axioms ALLIS.HilbertJcpSeparation.source_history_or_static_candidate_cannot_override_current_nonadmission
#print axioms ALLIS.HilbertJcpSeparation.spatial_sandbox_to_hgeo_static_value_plane
#print axioms ALLIS.HilbertJcpSeparation.static_hgeo_qualification_does_not_self_authorize
#print axioms ALLIS.IntegratedQualification.all_gates_required
#print axioms ALLIS.IntegratedQualification.claimed_denied
#print axioms ALLIS.IntegratedQualification.qualification_not_production
#print axioms ALLIS.IntegratedQualification.revoked_denied
#print axioms ALLIS.ProductionClosure.Conversation.absent_use_authority_denied
#print axioms ALLIS.ProductionClosure.Conversation.admitted_refs_in_scope
#print axioms ALLIS.ProductionClosure.Conversation.allOK_member
#print axioms ALLIS.ProductionClosure.Conversation.begin_consumes
#print axioms ALLIS.ProductionClosure.Conversation.begin_result
#print axioms ALLIS.ProductionClosure.Conversation.changed_scope_denied
#print axioms ALLIS.ProductionClosure.Conversation.exact_read_plan
#print axioms ALLIS.ProductionClosure.Conversation.expired_disclosure_denied
#print axioms ALLIS.ProductionClosure.Conversation.finish_cannot_restore_read
#print axioms ALLIS.ProductionClosure.Conversation.finish_gate_required
#print axioms ALLIS.ProductionClosure.Conversation.finish_preserves_custody
#print axioms ALLIS.ProductionClosure.Conversation.fixture_authorized_summary
#print axioms ALLIS.ProductionClosure.Conversation.fixture_rejects_unexpected_field
#print axioms ALLIS.ProductionClosure.Conversation.incomplete_or_wrong_batch_denied
#print axioms ALLIS.ProductionClosure.Conversation.no_disclosure_authority_denied
#print axioms ALLIS.ProductionClosure.Conversation.no_repeat_disclosure
#print axioms ALLIS.ProductionClosure.Conversation.nonprivate_sink_denied
#print axioms ALLIS.ProductionClosure.Conversation.public_civic_denied
#print axioms ALLIS.ProductionClosure.Conversation.released_fields_in_scope
#print axioms ALLIS.ProductionClosure.Conversation.revoked_disclosure_denied
#print axioms ALLIS.ProductionClosure.Conversation.unverified_policy_binding_denied
#print axioms ALLIS.ProductionClosure.Conversation.wrong_subject_denied
#print axioms ALLIS.ProductionClosure.Cutover.active_writers_denied
#print axioms ALLIS.ProductionClosure.Cutover.commit_clears_pending
#print axioms ALLIS.ProductionClosure.Cutover.commit_new_epoch
#print axioms ALLIS.ProductionClosure.Cutover.commit_preserves_custody
#print axioms ALLIS.ProductionClosure.Cutover.commit_result
#print axioms ALLIS.ProductionClosure.Cutover.denied_step_unchanged
#print axioms ALLIS.ProductionClosure.Cutover.expired_permit_denied
#print axioms ALLIS.ProductionClosure.Cutover.finish_preserves_custody
#print axioms ALLIS.ProductionClosure.Cutover.finish_requires_binding_and_storage
#print axioms ALLIS.ProductionClosure.Cutover.gate_exact_permit
#print axioms ALLIS.ProductionClosure.Cutover.missing_independent_authority_denied
#print axioms ALLIS.ProductionClosure.Cutover.missing_lean_approval_denied
#print axioms ALLIS.ProductionClosure.Cutover.missing_storage_designation_denied
#print axioms ALLIS.ProductionClosure.Cutover.revoked_permit_denied
#print axioms ALLIS.ProductionClosure.Cutover.stale_disclosure_denied
#print axioms ALLIS.ProductionClosure.Cutover.stale_read_denied
#print axioms ALLIS.ProductionClosure.Cutover.step_epoch_monotone
#print axioms ALLIS.ProductionClosure.Cutover.step_preserves_custody
#print axioms ALLIS.ProductionClosure.Cutover.trace_consumed_denied
#print axioms ALLIS.ProductionClosure.Cutover.trace_epoch_monotone
#print axioms ALLIS.ProductionClosure.Cutover.trace_preserves_custody
#print axioms ALLIS.ProductionClosure.Cutover.trace_revoked_denied
#print axioms ALLIS.ProductionClosure.Cutover.unbound_runtime_denied
#print axioms ALLIS.ProductionClosure.Cutover.undrained_readers_denied
#print axioms ALLIS.ProductionClosure.Cutover.unqualified_procedure_denied
#print axioms ALLIS.ProductionClosure.Cutover.wrong_direction_denied
#print axioms ALLIS.ProductionClosure.Cutover.wrong_source_denied
#print axioms ALLIS.ProductionClosure.Cutover.wrong_target_denied
#print axioms ALLIS.ProductionClosure.Signing.begin_result
#print axioms ALLIS.ProductionClosure.Signing.changed_binding_denied
#print axioms ALLIS.ProductionClosure.Signing.changed_grant_denies_invocation
#print axioms ALLIS.ProductionClosure.Signing.claim_marks_role
#print axioms ALLIS.ProductionClosure.Signing.claim_preserves_other_role
#print axioms ALLIS.ProductionClosure.Signing.claim_preserves_used
#print axioms ALLIS.ProductionClosure.Signing.denied_or_successful_finish_cannot_restore_claim
#print axioms ALLIS.ProductionClosure.Signing.final_ledger_denies_invocation
#print axioms ALLIS.ProductionClosure.Signing.final_revocation_denies_invocation
#print axioms ALLIS.ProductionClosure.Signing.finish_preserves_used
#print axioms ALLIS.ProductionClosure.Signing.fixture_failed_revalidation_burns_claim
#print axioms ALLIS.ProductionClosure.Signing.fixture_two_distinct_roles_can_invoke
#print axioms ALLIS.ProductionClosure.Signing.no_repeat_invocation
#print axioms ALLIS.ProductionClosure.Signing.signer_collision_denies_invocation
#print axioms ALLIS.ProductionClosure.Signing.technical_eligibility_not_activation
#print axioms ALLIS.ProductionClosure.Signing.technical_eligibility_not_execution
#print axioms ALLIS.ProductionClosure.Signing.used_role_denied
#print axioms ALLIS.ProductionClosure.Signing.wrong_key_denied
#print axioms ALLIS.ProductionClosure.Signing.wrong_request_denied
#print axioms ALLIS.ProductionClosure.Storage.admitted_trace_cannot_reclaim
#print axioms ALLIS.ProductionClosure.Storage.alias_denied
#print axioms ALLIS.ProductionClosure.Storage.begin_consumes
#print axioms ALLIS.ProductionClosure.Storage.begin_requires_both
#print axioms ALLIS.ProductionClosure.Storage.database_drift_denied
#print axioms ALLIS.ProductionClosure.Storage.finish_clears_pending
#print axioms ALLIS.ProductionClosure.Storage.finish_drift_denied
#print axioms ALLIS.ProductionClosure.Storage.finish_preserves_custody
#print axioms ALLIS.ProductionClosure.Storage.finish_requires_both
#print axioms ALLIS.ProductionClosure.Storage.gate_exact_epoch
#print axioms ALLIS.ProductionClosure.Storage.gate_exact_identities
#print axioms ALLIS.ProductionClosure.Storage.ledger_snapshot_denied
#print axioms ALLIS.ProductionClosure.Storage.lost_writer_anchor_denied
#print axioms ALLIS.ProductionClosure.Storage.missing_reader_authority_denied
#print axioms ALLIS.ProductionClosure.Storage.missing_writer_authority_denied
#print axioms ALLIS.ProductionClosure.Storage.parent_drift_denied
#print axioms ALLIS.ProductionClosure.Storage.shm_drift_denied
#print axioms ALLIS.ProductionClosure.Storage.sibling_drift_denied
#print axioms ALLIS.ProductionClosure.Storage.sidecar_policy_denied
#print axioms ALLIS.ProductionClosure.Storage.stale_epoch_denied
#print axioms ALLIS.ProductionClosure.Storage.stale_restart_denied
#print axioms ALLIS.ProductionClosure.Storage.unstable_reader_anchor_denied
#print axioms ALLIS.ProductionClosure.Storage.wal_drift_denied
#print axioms ALLIS.ProductionClosure.Storage.writable_reader_denied
#print axioms ALLIS.ProductionClosure.System.deployment_clears_both
#print axioms ALLIS.ProductionClosure.System.output_requires_binding_storage
#print axioms ALLIS.ProductionClosure.System.preserves_refl
#print axioms ALLIS.ProductionClosure.System.preserves_trans
#print axioms ALLIS.ProductionClosure.System.read_begin_state
#print axioms ALLIS.ProductionClosure.System.read_finish_config
#print axioms ALLIS.ProductionClosure.System.recovery_clears_both
#print axioms ALLIS.ProductionClosure.System.revoke_clears_both
#print axioms ALLIS.ProductionClosure.System.revoked_signing_denied
#print axioms ALLIS.ProductionClosure.System.revoked_trace_signing_denied
#print axioms ALLIS.ProductionClosure.System.sign_begin_requires_claim
#print axioms ALLIS.ProductionClosure.System.signing_does_not_disclose
#print axioms ALLIS.ProductionClosure.System.step_preserves
#print axioms ALLIS.ProductionClosure.System.trace_epoch_monotone
#print axioms ALLIS.ProductionClosure.System.trace_no_second_claim
#print axioms ALLIS.ProductionClosure.System.trace_preserves
#print axioms ALLIS.ProductionClosure.System.trace_revoked_claim_denied
#print axioms ALLIS.ProductionClosure.System.trace_used_role_denied
#print axioms ALLIS.ProductionClosure.System.wrong_payload_signing_denied
#print axioms ALLIS.ProductionClosure.claim_consumes
#print axioms ALLIS.ProductionClosure.claim_result
#print axioms ALLIS.ProductionClosure.consumed_denied
#print axioms ALLIS.ProductionClosure.durable_revocation_denied
#print axioms ALLIS.ProductionClosure.expired_denied
#print axioms ALLIS.ProductionClosure.missing_guardian_denied
#print axioms ALLIS.ProductionClosure.missing_policy_denied
#print axioms ALLIS.ProductionClosure.missing_subject_denied
#print axioms ALLIS.ProductionClosure.missing_witness_denied
#print axioms ALLIS.ProductionClosure.no_second_claim
#print axioms ALLIS.ProductionClosure.premature_denied
#print axioms ALLIS.ProductionClosure.revoked_trace_denied
#print axioms ALLIS.ProductionClosure.scope_mismatch_denied
#print axioms ALLIS.ProductionClosure.step_preserves_consumption
#print axioms ALLIS.ProductionClosure.step_preserves_revocation
#print axioms ALLIS.ProductionClosure.trace_preserves_consumption
#print axioms ALLIS.ProductionClosure.trace_preserves_revocation
#print axioms ALLIS.Q6.authority_consumed
#print axioms ALLIS.Q6.authority_expired
#print axioms ALLIS.Q6.authority_positive
#print axioms ALLIS.Q6.authority_revoked
#print axioms ALLIS.Q6.belief_missing_authority
#print axioms ALLIS.Q6.belief_missing_permission
#print axioms ALLIS.Q6.belief_missing_qualification
#print axioms ALLIS.Q6.belief_positive
#print axioms ALLIS.Q6.belief_replay
#print axioms ALLIS.Q6.belief_stale_config
#print axioms ALLIS.Q6.belief_substituted_evidence
#print axioms ALLIS.Q6.belief_wrong_predecessor
#print axioms ALLIS.Q6.belief_wrong_revision
#print axioms ALLIS.Q6.dgm_failed_connector
#print axioms ALLIS.Q6.dgm_missing_lean
#print axioms ALLIS.Q6.disabled_dgm_not_global_freeze
#print axioms ALLIS.Q6.historical_terminal_totality_false
#print axioms ALLIS.Q6.identity_not_rank_one
#print axioms ALLIS.Q6.read_missing_authority
#print axioms ALLIS.Q6.read_positive
#print axioms ALLIS.Q6.read_stale_config
#print axioms ALLIS.Q6.restored_durable_revocation
#print axioms ALLIS.Q6.restored_not_read
#print axioms ALLIS.Q6.retraction_not_read
#print axioms ALLIS.Q6.retraction_retains_history
#print axioms ALLIS.Q6.revoked_not_read
#print axioms ALLIS.Q6B.amortized_break_even
#print axioms ALLIS.Q6B.civic_dense_coordinates
#print axioms ALLIS.Q6B.civic_equal_rank_threshold
#print axioms ALLIS.Q6B.civic_rank_3759_advantage
#print axioms ALLIS.Q6B.civic_rank_3760_no_advantage
#print axioms ALLIS.Q6B.civic_rank_one_advantage
#print axioms ALLIS.Q6B.civic_rank_one_arithmetic
#print axioms ALLIS.Q6B.civic_rank_one_coordinates
#print axioms ALLIS.Q6B.denseCost_formula
#print axioms ALLIS.Q6B.dot_sum_left
#print axioms ALLIS.Q6B.dot_sum_right
#print axioms ALLIS.Q6B.factorCost_formula
#print axioms ALLIS.Q6B.factorCost_monotone
#print axioms ALLIS.Q6B.factorStorage_monotone
#print axioms ALLIS.Q6B.factorized_dot4
#print axioms ALLIS.Q6B.loopCost_eq
#print axioms ALLIS.Q6B.pure_dot4
#print axioms ALLIS.Q6B.rank_dot
#print axioms ALLIS.Q6B.setup_cannot_rescue_slower_query
#print axioms ALLIS.Q6B.storage_saving_not_arithmetic_saving
#print axioms ALLIS.Q6C.dot_comm
#print axioms ALLIS.Q6C.dot_error_bound
#print axioms ALLIS.Q6C.dot_sub_left
#print axioms ALLIS.Q6C.dot_two_sided_error
#print axioms ALLIS.Q6C.factorized_score_error
#print axioms ALLIS.Q6C.strict_order_of_margin
#print axioms ALLIS.Q6C.sum_abs_bound
#print axioms ALLIS.Q6C.threshold_accept_sound
#print axioms ALLIS.Q6C.threshold_reject_sound
#print axioms ALLIS.Q6C.touching_margin_tie
#print axioms ALLIS.Q6C.uniform_dot_error
#print axioms ALLIS.Q6C.uniform_error_bound
#print axioms ALLIS.Q6D.all_fallback_no_gain
#print axioms ALLIS.Q6D.ambiguous_interval_fallback
#print axioms ALLIS.Q6D.batch_break_even
#print axioms ALLIS.Q6D.certified_accept
#print axioms ALLIS.Q6D.certified_false_sound
#print axioms ALLIS.Q6D.certified_reject
#print axioms ALLIS.Q6D.certified_true_sound
#print axioms ALLIS.Q6D.dense_certificate_no_gain
#print axioms ALLIS.Q6D.fallback_cost_monotone
#print axioms ALLIS.Q6D.fallback_count_le_length
#print axioms ALLIS.Q6D.hybrid_threshold_correct
#print axioms ALLIS.Q6D.missing_certificate_fallback
#print axioms ALLIS.Q6D.negative_budget_fallback
#print axioms ALLIS.Q6D.release_equivalence
#print axioms ALLIS.Q6D.release_requires_authority
#print axioms ALLIS.Q6D.slow_attempt_no_gain
#print axioms ALLIS.Q6D.three_fallbacks_no_gain
#print axioms ALLIS.Q6D.two_fallbacks_gain
#print axioms ALLIS.Q6D.workload_break_even
#print axioms ALLIS.Q6E.certified_no_fallback
#print axioms ALLIS.Q6E.dense_cost_model
#print axioms ALLIS.Q6E.dotLoop_cost
#print axioms ALLIS.Q6E.dotLoop_value
#print axioms ALLIS.Q6E.execute_correct
#print axioms ALLIS.Q6E.governed_correct
#print axioms ALLIS.Q6E.integer_choice_agrees
#print axioms ALLIS.Q6E.malformed_shape_rejected
#print axioms ALLIS.Q6E.missing_uses_fallback
#print axioms ALLIS.Q6E.pairLoop_cost
#print axioms ALLIS.Q6E.pairLoop_value
#print axioms ALLIS.Q6E.rankLoop_cost
#print axioms ALLIS.Q6E.rankLoop_value
#print axioms ALLIS.Q6E.rank_cost_model
#print axioms ALLIS.Q6E.unauthorized_no_reference
#print axioms ALLIS.Q6F.budget_nonneg
#print axioms ALLIS.Q6F.certified_prefix_correct
#print axioms ALLIS.Q6F.dot_mass_bound
#print axioms ALLIS.Q6F.pair_mass_bound
#print axioms ALLIS.Q6F.prefix_error
#print axioms ALLIS.Q6F.rankLoop_append
#print axioms ALLIS.Q6F.scoreAgainst_bound
#print axioms ALLIS.Q6F.scoreAgainst_correspondence
#print axioms ALLIS.Q6F.score_append
#print axioms ALLIS.Q6F.score_bound
#print axioms ALLIS.Q6F.score_correspondence
#print axioms ALLIS.Q6F.stateMass_nonneg
#print axioms ALLIS.Q6F.termMass_nonneg
#print axioms ALLIS.Q6F.vectorMass_nonneg
#print axioms ALLIS.Q6G.all_fallback_no_saving
#print axioms ALLIS.Q6G.cached_break_even
#print axioms ALLIS.Q6G.cached_budget_eq
#print axioms ALLIS.Q6G.cached_budget_nonneg
#print axioms ALLIS.Q6G.cached_decision_correct
#print axioms ALLIS.Q6G.cached_decision_eq
#print axioms ALLIS.Q6G.cached_error
#print axioms ALLIS.Q6G.residual_reference_exact
#print axioms ALLIS.Q6G.unauthorized_cached
#print axioms ALLIS.Q6H.civic_storage_8
#print axioms ALLIS.Q6H.civic_work_8
#print axioms ALLIS.Q6H.pure2_dot
#print axioms ALLIS.Q6H.rank_one_work
#print axioms ALLIS.Q6H.storage_equal
#print axioms ALLIS.Q6H.storage_rank_one
#print axioms ALLIS.Q6H.transfer_exact
#print axioms ALLIS.Q6H.transfer_reorder
#print axioms ALLIS.Q6H.transfer_twice
#print axioms ALLIS.Q6H.work_equal
#print axioms ALLIS.Q7B.binding_mismatch_denied
#print axioms ALLIS.Q7B.contracted_exact
#print axioms ALLIS.Q7B.expired_denied
#print axioms ALLIS.Q7B.false_geography_denied
#print axioms ALLIS.Q7B.handoff_success
#print axioms ALLIS.Q7B.missing_payload_check_denied
#print axioms ALLIS.Q7B.missing_relation_denied
#print axioms ALLIS.Q7B.no_semantic_read_denied
#print axioms ALLIS.Q7B.private_geo_denied
#print axioms ALLIS.Q7B.revoked_denied
#print axioms ALLIS.Q7B.same_marginals_different_joint
#print axioms ALLIS.Q7C.advance_consistent
#print axioms ALLIS.Q7C.consistent_exact
#print axioms ALLIS.Q7C.enter_consistent
#print axioms ALLIS.Q7C.initial_consistent
#print axioms ALLIS.Q7C.revoked_denied
#print axioms ALLIS.Q7C.score_add
#print axioms ALLIS.Q7C.stale_denied
#print axioms ALLIS.Q7C.step_consistent
#print axioms ALLIS.Q7C.step_retains_source
#print axioms ALLIS.Q7C.step_success
#print axioms ALLIS.Q7C.unauthorized_delta_denied
#print axioms ALLIS.Q7C.wrong_scope_denied
#print axioms ALLIS.Q7D.joint_invariant
#print axioms ALLIS.Q7D.reindex_roundtrip
#print axioms ALLIS.Q7D.response_invariant
#print axioms ALLIS.Q7D.revoked_transport_denied
#print axioms ALLIS.Q7D.stale_map_denied
#print axioms ALLIS.Q7D.swap_invariant
#print axioms ALLIS.Q7D.target_denied
#print axioms ALLIS.Q7D.translation_invariant
#print axioms ALLIS.Q7D.transport_success
#print axioms ALLIS.Q7D.unverified_map_denied
#print axioms ALLIS.Q7D.view_exact
#print axioms ALLIS.Q7D.view_retains_identity
#print axioms ALLIS.Q7D.wrong_source_denied
#print axioms ALLIS.Q7E.bond_response_exact
#print axioms ALLIS.Q7E.bond_score_exact
#print axioms ALLIS.Q7E.bond_score_reordered
#print axioms ALLIS.Q7E.joint_retains_source
#print axioms ALLIS.Q7E.joint_success
#print axioms ALLIS.Q7E.joint_transition_exact
#print axioms ALLIS.Q7E.mix_expand
#print axioms ALLIS.Q7E.mix_inverse
#print axioms ALLIS.Q7E.revoked_joint_denied
#print axioms ALLIS.Q7E.same_row_denied
#print axioms ALLIS.Q7E.stale_joint_denied
#print axioms ALLIS.Q7E.start_exact
#print axioms ALLIS.Q7E.unauthorized_joint_denied
#print axioms ALLIS.Q7F.combined_score
#print axioms ALLIS.Q7F.expand_reindex
#print axioms ALLIS.Q7F.gauge_expand
#print axioms ALLIS.Q7F.gauge_mix_commute
#print axioms ALLIS.Q7F.gauge_preserves_relation
#print axioms ALLIS.Q7F.gauge_reindex_commute
#print axioms ALLIS.Q7F.gauge_retains_source
#print axioms ALLIS.Q7F.gauge_score
#print axioms ALLIS.Q7F.gauge_success
#print axioms ALLIS.Q7F.left_gauge_inverse
#print axioms ALLIS.Q7F.revoked_gauge_denied
#print axioms ALLIS.Q7F.right_gauge_inverse
#print axioms ALLIS.Q7F.stale_gauge_denied
#print axioms ALLIS.Q7F.unauthorized_gauge_denied
#print axioms ALLIS.Q7G.adaptive_revoked
#print axioms ALLIS.Q7G.adaptive_source
#print axioms ALLIS.Q7G.adaptive_stale
#print axioms ALLIS.Q7G.adaptive_success
#print axioms ALLIS.Q7G.adaptive_transition
#print axioms ALLIS.Q7G.adaptive_unauthorized
#print axioms ALLIS.Q7G.canonical_gauge_score
#print axioms ALLIS.Q7G.choose_exact
#print axioms ALLIS.Q7G.estimate_fallback
#print axioms ALLIS.Q7G.evolve_exact
#print axioms ALLIS.Q7G.query_exact
#print axioms ALLIS.Q7G.query_unauthorized
#print axioms ALLIS.Q7G.read_exact
#print axioms ALLIS.Q7G.start_relation
#print axioms ALLIS.Q7G.unverified_direct
#print axioms ALLIS.Q7G.view_relation
#print axioms ALLIS.Q7G.view_score
#print axioms ALLIS.Q9F.ambiguity_not_support
#print axioms ALLIS.Q9F.collision_no_exact_decoder
#print axioms ALLIS.Q9F.denial_withheld
#print axioms ALLIS.Q9F.empty_not_support
#print axioms ALLIS.Q9F.refute_sound
#print axioms ALLIS.Q9F.support_requires_both
#print axioms ALLIS.Q9F.support_sound
#print axioms ALLIS.Q9G.interval_cannot_reverse
#print axioms ALLIS.Q9G.possible_false_iff_not_lower
#print axioms ALLIS.Q9G.possible_true_iff_upper
#print axioms ALLIS.Q9H.ambiguity_persists_with_budget
#print axioms ALLIS.Q9H.mismatch_budget_coverage
#print axioms ALLIS.R16A.admitted_compose
#print axioms ALLIS.R16A.bound_exact
#print axioms ALLIS.R16A.composition_result_exact
#print axioms ALLIS.R16A.people_substitution_denied
#print axioms ALLIS.R16A.same_evidence_unique_inputs
#print axioms ALLIS.R16A.stale_configuration_denied
#print axioms ALLIS.R16A.unbound_accepts_any_inputs
#print axioms ALLIS.R16A.zero_time_erases_people
#print axioms ALLIS.R16B.fillZero_is_completion
#print axioms ALLIS.R16B.finite_chart_complete
#print axioms ALLIS.R16B.finite_chart_dimension
#print axioms ALLIS.R16B.missing_coordinate_two_completions
#print axioms ALLIS.R16B.restriction_idempotent
#print axioms ALLIS.R16B.restriction_preserves_completion
#print axioms ALLIS.R16B.total_observations_unique
#print axioms ALLIS.R16B.zero_fill_not_injective
#print axioms ALLIS.R16C.integer_score_cast
#print axioms ALLIS.R16C.missing_active_score_ambiguity
#print axioms ALLIS.R16C.score_agrees_when_missing_zero
#print axioms ALLIS.R16C.step_score_determined
#print axioms ALLIS.R16C.step_translates_completion
#print axioms ALLIS.R16C.translate_completion_iff
#print axioms ALLIS.R16C.translate_exact_image
#print axioms ALLIS.R16C.translate_none_iff
#print axioms ALLIS.R16D.active_missing_ambiguous
#print axioms ALLIS.R16D.determined_score_verdict
#print axioms ALLIS.R16D.failed_rejoin_withheld
#print axioms ALLIS.R16D.review_active_missing_ambiguous
#print axioms ALLIS.R16D.review_mismatched_claim_conflict
#print axioms ALLIS.R16D.review_refute_sound
#print axioms ALLIS.R16D.review_support_sound
#print axioms ALLIS.R16D.score_reaches_every_value
#print axioms ALLIS.R16D.score_refute_sound
#print axioms ALLIS.R16D.score_support_sound
#print axioms ALLIS.R16E.executable_active_missing
#print axioms ALLIS.R16E.executable_refines
#print axioms ALLIS.R16E.executable_refute_sound
#print axioms ALLIS.R16E.executable_support_sound
#print axioms ALLIS.R16E.lift_holds_iff
#print axioms ALLIS.R16E.lift_missing_iff
#print axioms ALLIS.R16E.lift_score
#print axioms ALLIS.authorized_receipt_requirements
#print axioms ALLIS.guardian_signature_required
#print axioms ALLIS.missing_receipt_denied
#print axioms ALLIS.other_subject_denied
#print axioms ALLIS.subject_signature_required
#print axioms ALLIS.R16F.same_claim_iff
#print axioms ALLIS.R16F.executable_review_refines
#print axioms ALLIS.R16F.rejoin_lift
#print axioms ALLIS.R16F.after_rejoin_refines
#print axioms ALLIS.R16F.failed_rejoin_withheld
#print axioms ALLIS.R16F.mismatch_conflict
#print axioms ALLIS.R16F.review_support_sound
#print axioms ALLIS.R16F.review_refute_sound
