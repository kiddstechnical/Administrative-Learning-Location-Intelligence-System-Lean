# 📚 December theorem inventory

The inventory gives each theorem a name, a location, and a list of principles. The name offers a first hint about the subject. The Lean statement itself holds the full meaning. The location links to the exact line in the original file. Readers can open it and see the conditions behind the result.

The principles are the standard axioms of Lean a result depends on, and some results need none. Lean's own helper facts stay in the [published result files](../source/r0222/published), outside this count of 772. Name, location, and principles help a reader find and judge each theorem.

| Axioms used | Stated theorems |
|---|---:|
| `propext` | 326 |
| `Classical.choice`, `Quot.sound`, `propext` | 233 |
| none | 126 |
| `Quot.sound`, `propext` | 87 |
| **Total** | **772** |

| Theorem family | Modules | Stated theorems |
|---|---:|---:|
| Release: authorized adoption | 10 | 31 |
| Release: conversational admission | 7 | 7 |
| Release: integration and standing permission | 2 | 9 |
| Hilbert foundations and separation | 7 | 74 |
| Production closure models | 6 | 129 |
| Computational and cognitive models | 12 | 171 |
| How one question is answered | 1 | 15 |
| H_people | 1 | 27 |
| Memory path | 1 | 35 |
| Memory sync | 1 | 43 |
| Supporting mathematical models | 19 | 231 |

## Release: authorized adoption

### `ALLIS.AuthorizedAdoption.AuthorizationPredicateChecks`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.AuthorizedAdoption.vtime_implies_expiry_after_issue` | [5](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/AuthorizationPredicateChecks.lean#L5) | none |
| `ALLIS.AuthorizedAdoption.vtime_implies_not_before_issue` | [12](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/AuthorizationPredicateChecks.lean#L12) | none |
| `ALLIS.AuthorizedAdoption.vtime_implies_not_after_expiry` | [19](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/AuthorizationPredicateChecks.lean#L19) | none |
| `ALLIS.AuthorizedAdoption.vevalbody_implies_source_binding` | [26](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/AuthorizationPredicateChecks.lean#L26) | none |
| `ALLIS.AuthorizedAdoption.vevalbody_implies_compile_success` | [32](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/AuthorizationPredicateChecks.lean#L32) | none |
| `ALLIS.AuthorizedAdoption.vevalbody_implies_benchmark_success` | [38](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/AuthorizationPredicateChecks.lean#L38) | none |
| `ALLIS.AuthorizedAdoption.required_envelope_implies_binding` | [44](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/AuthorizationPredicateChecks.lean#L44) | none |

### `ALLIS.AuthorizedAdoption.Bootstrap`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.AuthorizedAdoption.lean_bootstrap_arithmetic` | [10](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/Bootstrap.lean#L10) | none |
| `ALLIS.AuthorizedAdoption.lean_bootstrap_implication` | [13](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/Bootstrap.lean#L13) | none |

### `ALLIS.AuthorizedAdoption.NBBAndPublicationSemantics`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.AuthorizedAdoption.publish_implies_nbb_validation` | [77](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/NBBAndPublicationSemantics.lean#L77) | none |
| `ALLIS.AuthorizedAdoption.nbb_validation_implies_valid_authorization` | [97](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/NBBAndPublicationSemantics.lean#L97) | none |

### `ALLIS.AuthorizedAdoption.P12C09`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.AuthorizedAdoption.P12C_09_terminal_totality_disproven` | [29](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/P12C09.lean#L29) | none |
| `ALLIS.AuthorizedAdoption.P12C_09_counterexample_witness` | [50](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/P12C09.lean#L50) | none |

### `ALLIS.AuthorizedAdoption.StateAndReceiptChecks`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.AuthorizedAdoption.vtarget_implies_containment` | [5](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/StateAndReceiptChecks.lean#L5) | none |
| `ALLIS.AuthorizedAdoption.vtarget_implies_allowance` | [12](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/StateAndReceiptChecks.lean#L12) | none |
| `ALLIS.AuthorizedAdoption.reserve_success_implies_fresh` | [19](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/StateAndReceiptChecks.lean#L19) | none |
| `ALLIS.AuthorizedAdoption.reserve_success_implies_spent` | [26](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/StateAndReceiptChecks.lean#L26) | none |
| `ALLIS.AuthorizedAdoption.prior_spent_precludes_freshness` | [34](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/StateAndReceiptChecks.lean#L34) | none |
| `ALLIS.AuthorizedAdoption.rreceipt_implies_authorization_id_binding` | [42](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/StateAndReceiptChecks.lean#L42) | none |

### `ALLIS.AuthorizedAdoption.T12DA`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.AuthorizedAdoption.T12D_A_authorized_application_gating` | [31](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/T12DA.lean#L31) | none |
| `ALLIS.AuthorizedAdoption.T12D_A_target_safety_expansion` | [109](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/T12DA.lean#L109) | none |

### `ALLIS.AuthorizedAdoption.T12DB`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.AuthorizedAdoption.T12D_B_invalid_authorization_fail_closed` | [27](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/T12DB.lean#L27) | none |

### `ALLIS.AuthorizedAdoption.T12DC`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.AuthorizedAdoption.T12D_C_empty_spool_non_application` | [29](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/T12DC.lean#L29) | none |

### `ALLIS.AuthorizedAdoption.TerminalizationSemantics`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.AuthorizedAdoption.CE001_is_valid` | [87](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/TerminalizationSemantics.lean#L87) | none |
| `ALLIS.AuthorizedAdoption.CE001_starts_claimed` | [96](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/TerminalizationSemantics.lean#L96) | none |
| `ALLIS.AuthorizedAdoption.CE001_finish_claim_fails` | [100](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/TerminalizationSemantics.lean#L100) | none |
| `ALLIS.AuthorizedAdoption.CE001_remains_claimed` | [104](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/TerminalizationSemantics.lean#L104) | none |
| `ALLIS.AuthorizedAdoption.CE001_not_terminal_completed` | [108](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/TerminalizationSemantics.lean#L108) | none |
| `ALLIS.AuthorizedAdoption.CE001_not_terminal_rejected` | [113](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/TerminalizationSemantics.lean#L113) | none |

### `ALLIS.AuthorizedAdoption.WorkerClaimSemantics`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.AuthorizedAdoption.empty_incoming_implies_empty_claim` | [63](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/WorkerClaimSemantics.lean#L63) | none |
| `ALLIS.AuthorizedAdoption.empty_claim_implies_no_authorized_apply` | [72](../source/r0222/sources/full-project/ALLIS/AuthorizedAdoption/WorkerClaimSemantics.lean#L72) | none |

## Release: conversational admission

### `ALLIS.ConversationalAdmission.Semantics`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.ConversationalAdmission.unauthenticated_request_not_admitted` | [44](../source/r0222/sources/full-project/ALLIS/ConversationalAdmission/Semantics.lean#L44) | propext |

### `ALLIS.ConversationalAdmission.TChatA`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.ConversationalAdmission.TCHAT_A_server_derived_authenticated_identity` | [11](../source/r0222/sources/full-project/ALLIS/ConversationalAdmission/TChatA.lean#L11) | none |

### `ALLIS.ConversationalAdmission.TChatB`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.ConversationalAdmission.TCHAT_B_browser_identity_is_nonauthoritative` | [12](../source/r0222/sources/full-project/ALLIS/ConversationalAdmission/TChatB.lean#L12) | none |

### `ALLIS.ConversationalAdmission.TChatC`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.ConversationalAdmission.TCHAT_C_canonical_scalar_user_id_not_invented` | [11](../source/r0222/sources/full-project/ALLIS/ConversationalAdmission/TChatC.lean#L11) | none |

### `ALLIS.ConversationalAdmission.TChatD`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.ConversationalAdmission.TCHAT_D_distinct_authenticated_sessions_remain_identity_isolated` | [11](../source/r0222/sources/full-project/ALLIS/ConversationalAdmission/TChatD.lean#L11) | none |

### `ALLIS.ConversationalAdmission.TChatE`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.ConversationalAdmission.TCHAT_E_ordinary_chat_does_not_create_governance_authority` | [12](../source/r0222/sources/full-project/ALLIS/ConversationalAdmission/TChatE.lean#L12) | none |

### `ALLIS.ConversationalAdmission.TChatF`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.ConversationalAdmission.TCHAT_F_ordinary_chat_does_not_authorize_hpeople_secret_disclosure` | [11](../source/r0222/sources/full-project/ALLIS/ConversationalAdmission/TChatF.lean#L11) | none |

## Release: integration and standing permission

### `IntegratedQualification`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.IntegratedQualification.all_gates_required` | [19](../source/r0222/sources/full-project/IntegratedQualification.lean#L19) | none |
| `ALLIS.IntegratedQualification.revoked_denied` | [23](../source/r0222/sources/full-project/IntegratedQualification.lean#L23) | none |
| `ALLIS.IntegratedQualification.claimed_denied` | [31](../source/r0222/sources/full-project/IntegratedQualification.lean#L31) | none |
| `ALLIS.IntegratedQualification.qualification_not_production` | [40](../source/r0222/sources/full-project/IntegratedQualification.lean#L40) | none |

### `R0209StandingRelease`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.R0209StandingRelease.journalOnlyDenied` | [16](../source/r0222/sources/live-release/R0209StandingRelease.lean#L16) | none |
| `ALLIS.R0209StandingRelease.revokedDenied` | [22](../source/r0222/sources/live-release/R0209StandingRelease.lean#L22) | none |
| `ALLIS.R0209StandingRelease.unadoptedDenied` | [28](../source/r0222/sources/live-release/R0209StandingRelease.lean#L28) | none |
| `ALLIS.R0209StandingRelease.deliveryRequiresCurrentPost` | [37](../source/r0222/sources/live-release/R0209StandingRelease.lean#L37) | none |
| `ALLIS.R0209StandingRelease.deliveryRequiresAck` | [41](../source/r0222/sources/live-release/R0209StandingRelease.lean#L41) | none |

## Hilbert foundations and separation

### `ALLIS.Computational.HilbertFoundations`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Computational.HilbertFoundations.carrier_complete` | [15](../source/r0222/sources/full-project/ALLIS/Computational/HilbertFoundations.lean#L15) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.HilbertFoundations.normalization_idempotent` | [18](../source/r0222/sources/full-project/ALLIS/Computational/HilbertFoundations.lean#L18) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.HilbertFoundations.normalized_nonzero` | [26](../source/r0222/sources/full-project/ALLIS/Computational/HilbertFoundations.lean#L26) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.HilbertFoundations.normalized_set_not_submodule` | [33](../source/r0222/sources/full-project/ALLIS/Computational/HilbertFoundations.lean#L33) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.HilbertFoundations.comparison_contract_required` | [112](../source/r0222/sources/full-project/ALLIS/Computational/HilbertFoundations.lean#L112) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.HilbertFoundations.comparison_mismatch_denied` | [118](../source/r0222/sources/full-project/ALLIS/Computational/HilbertFoundations.lean#L118) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.HilbertFoundations.comparison_semantics_denied` | [123](../source/r0222/sources/full-project/ALLIS/Computational/HilbertFoundations.lean#L123) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.HilbertFoundations.comparison_authority_denied` | [128](../source/r0222/sources/full-project/ALLIS/Computational/HilbertFoundations.lean#L128) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.HilbertFoundations.comparison_result` | [133](../source/r0222/sources/full-project/ALLIS/Computational/HilbertFoundations.lean#L133) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.HilbertFoundations.missing_source_correspondence` | [143](../source/r0222/sources/full-project/ALLIS/Computational/HilbertFoundations.lean#L143) | propext |
| `ALLIS.Computational.HilbertFoundations.missing_runtime_correspondence` | [147](../source/r0222/sources/full-project/ALLIS/Computational/HilbertFoundations.lean#L147) | propext |
| `ALLIS.Computational.HilbertFoundations.persistence_authority_required` | [151](../source/r0222/sources/full-project/ALLIS/Computational/HilbertFoundations.lean#L151) | propext |
| `ALLIS.Computational.HilbertFoundations.contextual_authority_required` | [155](../source/r0222/sources/full-project/ALLIS/Computational/HilbertFoundations.lean#L155) | propext |
| `ALLIS.Computational.HilbertFoundations.jcp_authority_required` | [159](../source/r0222/sources/full-project/ALLIS/Computational/HilbertFoundations.lean#L159) | propext |
| `ALLIS.Computational.HilbertFoundations.jcp_field_required` | [163](../source/r0222/sources/full-project/ALLIS/Computational/HilbertFoundations.lean#L163) | propext |
| `ALLIS.Computational.HilbertFoundations.jcp_projection_required` | [167](../source/r0222/sources/full-project/ALLIS/Computational/HilbertFoundations.lean#L167) | propext |
| `ALLIS.Computational.HilbertFoundations.historical_geo_nonadmitted` | [183](../source/r0222/sources/full-project/ALLIS/Computational/HilbertFoundations.lean#L183) | propext |
| `ALLIS.Computational.HilbertFoundations.historical_p_nonadmitted` | [186](../source/r0222/sources/full-project/ALLIS/Computational/HilbertFoundations.lean#L186) | propext |
| `ALLIS.Computational.HilbertFoundations.historical_people_nonadmitted` | [189](../source/r0222/sources/full-project/ALLIS/Computational/HilbertFoundations.lean#L189) | propext |
| `ALLIS.Computational.HilbertFoundations.temporal_labels_distinct` | [192](../source/r0222/sources/full-project/ALLIS/Computational/HilbertFoundations.lean#L192) | none |
| `ALLIS.Computational.HilbertFoundations.civic_private_labels_distinct` | [194](../source/r0222/sources/full-project/ALLIS/Computational/HilbertFoundations.lean#L194) | none |
| `ALLIS.Computational.HilbertFoundations.fixture_equal_vectors_incompatible_contracts` | [208](../source/r0222/sources/full-project/ALLIS/Computational/HilbertFoundations.lean#L208) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.HilbertFoundations.fixture_qualification_not_authority` | [216](../source/r0222/sources/full-project/ALLIS/Computational/HilbertFoundations.lean#L216) | none |

### `ALLIS.Computational.TensorComposition`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Computational.TensorComposition.pair_add_left` | [24](../source/r0222/sources/full-project/ALLIS/Computational/TensorComposition.lean#L24) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.TensorComposition.pair_add_right` | [29](../source/r0222/sources/full-project/ALLIS/Computational/TensorComposition.lean#L29) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.TensorComposition.pair_zero_left` | [34](../source/r0222/sources/full-project/ALLIS/Computational/TensorComposition.lean#L34) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.TensorComposition.pair_zero_right` | [37](../source/r0222/sources/full-project/ALLIS/Computational/TensorComposition.lean#L37) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.TensorComposition.pair_dimension` | [40](../source/r0222/sources/full-project/ALLIS/Computational/TensorComposition.lean#L40) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.TensorComposition.civic_dimension_hypothetical` | [43](../source/r0222/sources/full-project/ALLIS/Computational/TensorComposition.lean#L43) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.TensorComposition.cartesian_dimension` | [47](../source/r0222/sources/full-project/ALLIS/Computational/TensorComposition.lean#L47) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.TensorComposition.tensor_not_cartesian_dimension` | [50](../source/r0222/sources/full-project/ALLIS/Computational/TensorComposition.lean#L50) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.TensorComposition.tensor_not_h384_dimension` | [55](../source/r0222/sources/full-project/ALLIS/Computational/TensorComposition.lean#L55) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.TensorComposition.outer_add_left` | [63](../source/r0222/sources/full-project/ALLIS/Computational/TensorComposition.lean#L63) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.TensorComposition.outer_add_right` | [67](../source/r0222/sources/full-project/ALLIS/Computational/TensorComposition.lean#L67) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.TensorComposition.outer_scale_left` | [71](../source/r0222/sources/full-project/ALLIS/Computational/TensorComposition.lean#L71) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.TensorComposition.outer_scale_right` | [75](../source/r0222/sources/full-project/ALLIS/Computational/TensorComposition.lean#L75) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.TensorComposition.outer_inner_factorization` | [82](../source/r0222/sources/full-project/ALLIS/Computational/TensorComposition.lean#L82) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.TensorComposition.civic_missing_authority` | [124](../source/r0222/sources/full-project/ALLIS/Computational/TensorComposition.lean#L124) | propext |
| `ALLIS.Computational.TensorComposition.civic_protected_factor_denied` | [128](../source/r0222/sources/full-project/ALLIS/Computational/TensorComposition.lean#L128) | propext |
| `ALLIS.Computational.TensorComposition.civic_people_context_denied` | [132](../source/r0222/sources/full-project/ALLIS/Computational/TensorComposition.lean#L132) | propext |
| `ALLIS.Computational.TensorComposition.civic_runtime_correspondence_required` | [136](../source/r0222/sources/full-project/ALLIS/Computational/TensorComposition.lean#L136) | propext |
| `ALLIS.Computational.TensorComposition.civic_success_requires_gate` | [140](../source/r0222/sources/full-project/ALLIS/Computational/TensorComposition.lean#L140) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.TensorComposition.composition_not_jcp_authority` | [150](../source/r0222/sources/full-project/ALLIS/Computational/TensorComposition.lean#L150) | propext |
| `ALLIS.Computational.TensorComposition.composition_not_jcp_field` | [155](../source/r0222/sources/full-project/ALLIS/Computational/TensorComposition.lean#L155) | propext |

### `CommonsProofs.HCommons`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Commons.inner_symm` | [36](../source/r0222/sources/full-project/CommonsProofs/HCommons.lean#L36) | Classical.choice, Quot.sound, propext |
| `ALLIS.Commons.inner_nonneg` | [43](../source/r0222/sources/full-project/CommonsProofs/HCommons.lean#L43) | Classical.choice, Quot.sound, propext |

### `CommonsProofs.Noninvertibility`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Commons.release_indistinguishable` | [24](../source/r0222/sources/full-project/CommonsProofs/Noninvertibility.lean#L24) | Classical.choice, Quot.sound, propext |

### `CommonsProofs.Orthogonality`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Commons.inner_eq_zero_of_disjointSupport` | [20](../source/r0222/sources/full-project/CommonsProofs/Orthogonality.lean#L20) | Classical.choice, Quot.sound, propext |

### `H384`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.H384Candidate.coordinate_count` | [35](../source/r0222/sources/full-project/H384.lean#L35) | Classical.choice, Quot.sound, propext |
| `ALLIS.H384Candidate.finrank_eq_384` | [40](../source/r0222/sources/full-project/H384.lean#L40) | Classical.choice, Quot.sound, propext |
| `ALLIS.H384Candidate.inner_eq_coordinate_sum` | [48](../source/r0222/sources/full-project/H384.lean#L48) | Classical.choice, Quot.sound, propext |
| `ALLIS.H384Candidate.norm_sq_is_inner` | [58](../source/r0222/sources/full-project/H384.lean#L58) | Classical.choice, Quot.sound, propext |
| `ALLIS.H384Candidate.norm_sq_eq_coordinate_square_sum` | [68](../source/r0222/sources/full-project/H384.lean#L68) | Classical.choice, Quot.sound, propext |
| `ALLIS.H384Candidate.distance_is_norm_difference` | [78](../source/r0222/sources/full-project/H384.lean#L78) | Classical.choice, Quot.sound, propext |
| `ALLIS.H384Candidate.normalized_iff_norm_eq_one` | [105](../source/r0222/sources/full-project/H384.lean#L105) | Classical.choice, Quot.sound, propext |
| `ALLIS.H384Candidate.zero_not_normalized` | [111](../source/r0222/sources/full-project/H384.lean#L111) | Classical.choice, Quot.sound, propext |
| `ALLIS.H384Candidate.normalize_zero` | [116](../source/r0222/sources/full-project/H384.lean#L116) | Classical.choice, Quot.sound, propext |
| `ALLIS.H384Candidate.normalize_nonzero_has_norm_one` | [123](../source/r0222/sources/full-project/H384.lean#L123) | Classical.choice, Quot.sound, propext |
| `ALLIS.H384Candidate.normalize_eq_self_of_normalized` | [145](../source/r0222/sources/full-project/H384.lean#L145) | Classical.choice, Quot.sound, propext |
| `ALLIS.H384Candidate.normalize_idempotent_nonzero` | [169](../source/r0222/sources/full-project/H384.lean#L169) | Classical.choice, Quot.sound, propext |

### `HilbertJcpSeparationR3`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.HilbertJcpSeparation.spatial_sandbox_to_hgeo_static_value_plane` | [61](../source/r0222/sources/full-project/HilbertJcpSeparationR3.lean#L61) | none |
| `ALLIS.HilbertJcpSeparation.happ_x_hgeo_static_admission_correspondence` | [67](../source/r0222/sources/full-project/HilbertJcpSeparationR3.lean#L67) | none |
| `ALLIS.HilbertJcpSeparation.current_jcp_has_exactly_four_top_level_fields` | [82](../source/r0222/sources/full-project/HilbertJcpSeparationR3.lean#L82) | none |
| `ALLIS.HilbertJcpSeparation.current_jcp_has_no_hilbert_tensor_or_spatial_field_names` | [124](../source/r0222/sources/full-project/HilbertJcpSeparationR3.lean#L124) | none |
| `ALLIS.HilbertJcpSeparation.current_jcp_no_hilbert_admission` | [153](../source/r0222/sources/full-project/HilbertJcpSeparationR3.lean#L153) | none |
| `ALLIS.HilbertJcpSeparation.current_hgeo_not_admitted_to_jcp` | [159](../source/r0222/sources/full-project/HilbertJcpSeparationR3.lean#L159) | none |
| `ALLIS.HilbertJcpSeparation.current_hp_not_admitted_to_jcp` | [166](../source/r0222/sources/full-project/HilbertJcpSeparationR3.lean#L166) | none |
| `ALLIS.HilbertJcpSeparation.current_hpeople_not_admitted_to_jcp` | [173](../source/r0222/sources/full-project/HilbertJcpSeparationR3.lean#L173) | none |
| `ALLIS.HilbertJcpSeparation.hp_is_not_hgeo` | [180](../source/r0222/sources/full-project/HilbertJcpSeparationR3.lean#L180) | none |
| `ALLIS.HilbertJcpSeparation.hpeople_is_not_hgeo` | [185](../source/r0222/sources/full-project/HilbertJcpSeparationR3.lean#L185) | none |
| `ALLIS.HilbertJcpSeparation.r10_static_hgeo_candidate_is_not_live_jcp_admission` | [219](../source/r0222/sources/full-project/HilbertJcpSeparationR3.lean#L219) | none |
| `ALLIS.HilbertJcpSeparation.static_hgeo_qualification_does_not_self_authorize` | [225](../source/r0222/sources/full-project/HilbertJcpSeparationR3.lean#L225) | none |
| `ALLIS.HilbertJcpSeparation.absent_current_field_blocks_live_admission` | [234](../source/r0222/sources/full-project/HilbertJcpSeparationR3.lean#L234) | none |
| `ALLIS.HilbertJcpSeparation.source_history_or_static_candidate_cannot_override_current_nonadmission` | [244](../source/r0222/sources/full-project/HilbertJcpSeparationR3.lean#L244) | none |

## Production closure models

### `ALLIS.ProductionClosure.Authority`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.ProductionClosure.claim_result` | [58](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Authority.lean#L58) | propext |
| `ALLIS.ProductionClosure.scope_mismatch_denied` | [67](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Authority.lean#L67) | propext |
| `ALLIS.ProductionClosure.expired_denied` | [71](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Authority.lean#L71) | propext |
| `ALLIS.ProductionClosure.premature_denied` | [75](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Authority.lean#L75) | propext |
| `ALLIS.ProductionClosure.missing_witness_denied` | [79](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Authority.lean#L79) | propext |
| `ALLIS.ProductionClosure.missing_guardian_denied` | [83](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Authority.lean#L83) | propext |
| `ALLIS.ProductionClosure.missing_subject_denied` | [87](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Authority.lean#L87) | propext |
| `ALLIS.ProductionClosure.missing_policy_denied` | [91](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Authority.lean#L91) | propext |
| `ALLIS.ProductionClosure.consumed_denied` | [95](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Authority.lean#L95) | propext |
| `ALLIS.ProductionClosure.durable_revocation_denied` | [99](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Authority.lean#L99) | propext |
| `ALLIS.ProductionClosure.claim_consumes` | [103](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Authority.lean#L103) | propext |
| `ALLIS.ProductionClosure.step_preserves_consumption` | [123](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Authority.lean#L123) | propext |
| `ALLIS.ProductionClosure.step_preserves_revocation` | [127](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Authority.lean#L127) | propext |
| `ALLIS.ProductionClosure.trace_preserves_consumption` | [135](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Authority.lean#L135) | propext |
| `ALLIS.ProductionClosure.trace_preserves_revocation` | [143](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Authority.lean#L143) | propext |
| `ALLIS.ProductionClosure.no_second_claim` | [151](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Authority.lean#L151) | propext |
| `ALLIS.ProductionClosure.revoked_trace_denied` | [157](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Authority.lean#L157) | propext |

### `ALLIS.ProductionClosure.Conversation`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.ProductionClosure.Conversation.allOK_member` | [41](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Conversation.lean#L41) | propext |
| `ALLIS.ProductionClosure.Conversation.begin_result` | [86](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Conversation.lean#L86) | propext |
| `ALLIS.ProductionClosure.Conversation.public_civic_denied` | [99](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Conversation.lean#L99) | Quot.sound, propext |
| `ALLIS.ProductionClosure.Conversation.wrong_subject_denied` | [103](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Conversation.lean#L103) | Quot.sound, propext |
| `ALLIS.ProductionClosure.Conversation.absent_use_authority_denied` | [107](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Conversation.lean#L107) | Quot.sound, propext |
| `ALLIS.ProductionClosure.Conversation.unverified_policy_binding_denied` | [111](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Conversation.lean#L111) | Quot.sound, propext |
| `ALLIS.ProductionClosure.Conversation.admitted_refs_in_scope` | [115](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Conversation.lean#L115) | propext |
| `ALLIS.ProductionClosure.Conversation.begin_consumes` | [126](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Conversation.lean#L126) | propext |
| `ALLIS.ProductionClosure.Conversation.exact_read_plan` | [134](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Conversation.lean#L134) | propext |
| `ALLIS.ProductionClosure.Conversation.no_disclosure_authority_denied` | [181](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Conversation.lean#L181) | propext |
| `ALLIS.ProductionClosure.Conversation.nonprivate_sink_denied` | [186](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Conversation.lean#L186) | propext |
| `ALLIS.ProductionClosure.Conversation.expired_disclosure_denied` | [191](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Conversation.lean#L191) | propext |
| `ALLIS.ProductionClosure.Conversation.revoked_disclosure_denied` | [196](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Conversation.lean#L196) | propext |
| `ALLIS.ProductionClosure.Conversation.changed_scope_denied` | [201](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Conversation.lean#L201) | propext |
| `ALLIS.ProductionClosure.Conversation.incomplete_or_wrong_batch_denied` | [207](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Conversation.lean#L207) | propext |
| `ALLIS.ProductionClosure.Conversation.finish_gate_required` | [213](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Conversation.lean#L213) | propext |
| `ALLIS.ProductionClosure.Conversation.released_fields_in_scope` | [225](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Conversation.lean#L225) | propext |
| `ALLIS.ProductionClosure.Conversation.finish_preserves_custody` | [241](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Conversation.lean#L241) | propext |
| `ALLIS.ProductionClosure.Conversation.no_repeat_disclosure` | [245](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Conversation.lean#L245) | propext |
| `ALLIS.ProductionClosure.Conversation.finish_cannot_restore_read` | [249](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Conversation.lean#L249) | propext |
| `ALLIS.ProductionClosure.Conversation.fixture_authorized_summary` | [269](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Conversation.lean#L269) | propext |
| `ALLIS.ProductionClosure.Conversation.fixture_rejects_unexpected_field` | [272](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Conversation.lean#L272) | propext |

### `ALLIS.ProductionClosure.Cutover`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.ProductionClosure.Cutover.commit_result` | [95](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L95) | propext |
| `ALLIS.ProductionClosure.Cutover.gate_exact_permit` | [105](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L105) | propext |
| `ALLIS.ProductionClosure.Cutover.wrong_source_denied` | [114](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L114) | propext |
| `ALLIS.ProductionClosure.Cutover.wrong_target_denied` | [119](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L119) | propext |
| `ALLIS.ProductionClosure.Cutover.wrong_direction_denied` | [124](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L124) | propext |
| `ALLIS.ProductionClosure.Cutover.expired_permit_denied` | [129](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L129) | propext |
| `ALLIS.ProductionClosure.Cutover.revoked_permit_denied` | [134](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L134) | propext |
| `ALLIS.ProductionClosure.Cutover.missing_independent_authority_denied` | [139](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L139) | propext |
| `ALLIS.ProductionClosure.Cutover.missing_storage_designation_denied` | [147](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L147) | propext |
| `ALLIS.ProductionClosure.Cutover.missing_lean_approval_denied` | [152](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L152) | propext |
| `ALLIS.ProductionClosure.Cutover.active_writers_denied` | [157](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L157) | propext |
| `ALLIS.ProductionClosure.Cutover.undrained_readers_denied` | [162](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L162) | propext |
| `ALLIS.ProductionClosure.Cutover.unbound_runtime_denied` | [167](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L167) | propext |
| `ALLIS.ProductionClosure.Cutover.unqualified_procedure_denied` | [172](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L172) | propext |
| `ALLIS.ProductionClosure.Cutover.commit_new_epoch` | [177](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L177) | propext |
| `ALLIS.ProductionClosure.Cutover.commit_preserves_custody` | [185](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L185) | propext |
| `ALLIS.ProductionClosure.Cutover.commit_clears_pending` | [190](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L190) | propext |
| `ALLIS.ProductionClosure.Cutover.denied_step_unchanged` | [207](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L207) | propext |
| `ALLIS.ProductionClosure.Cutover.step_preserves_custody` | [212](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L212) | propext |
| `ALLIS.ProductionClosure.Cutover.step_epoch_monotone` | [219](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L219) | Quot.sound, propext |
| `ALLIS.ProductionClosure.Cutover.trace_preserves_custody` | [231](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L231) | propext |
| `ALLIS.ProductionClosure.Cutover.trace_epoch_monotone` | [238](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L238) | Quot.sound, propext |
| `ALLIS.ProductionClosure.Cutover.trace_consumed_denied` | [244](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L244) | propext |
| `ALLIS.ProductionClosure.Cutover.trace_revoked_denied` | [250](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L250) | propext |
| `ALLIS.ProductionClosure.Cutover.stale_read_denied` | [278](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L278) | propext |
| `ALLIS.ProductionClosure.Cutover.stale_disclosure_denied` | [284](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L284) | propext |
| `ALLIS.ProductionClosure.Cutover.finish_preserves_custody` | [291](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L291) | propext |
| `ALLIS.ProductionClosure.Cutover.finish_requires_binding_and_storage` | [299](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Cutover.lean#L299) | propext |

### `ALLIS.ProductionClosure.Signing`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.ProductionClosure.Signing.begin_result` | [78](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Signing.lean#L78) | propext |
| `ALLIS.ProductionClosure.Signing.used_role_denied` | [87](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Signing.lean#L87) | propext |
| `ALLIS.ProductionClosure.Signing.wrong_request_denied` | [91](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Signing.lean#L91) | propext |
| `ALLIS.ProductionClosure.Signing.wrong_key_denied` | [95](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Signing.lean#L95) | propext |
| `ALLIS.ProductionClosure.Signing.changed_binding_denied` | [99](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Signing.lean#L99) | propext |
| `ALLIS.ProductionClosure.Signing.claim_marks_role` | [104](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Signing.lean#L104) | propext |
| `ALLIS.ProductionClosure.Signing.claim_preserves_other_role` | [109](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Signing.lean#L109) | propext |
| `ALLIS.ProductionClosure.Signing.claim_preserves_used` | [114](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Signing.lean#L114) | propext |
| `ALLIS.ProductionClosure.Signing.changed_grant_denies_invocation` | [134](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Signing.lean#L134) | propext |
| `ALLIS.ProductionClosure.Signing.final_ledger_denies_invocation` | [139](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Signing.lean#L139) | propext |
| `ALLIS.ProductionClosure.Signing.final_revocation_denies_invocation` | [143](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Signing.lean#L143) | propext |
| `ALLIS.ProductionClosure.Signing.signer_collision_denies_invocation` | [147](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Signing.lean#L147) | propext |
| `ALLIS.ProductionClosure.Signing.finish_preserves_used` | [151](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Signing.lean#L151) | none |
| `ALLIS.ProductionClosure.Signing.no_repeat_invocation` | [154](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Signing.lean#L154) | none |
| `ALLIS.ProductionClosure.Signing.denied_or_successful_finish_cannot_restore_claim` | [157](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Signing.lean#L157) | propext |
| `ALLIS.ProductionClosure.Signing.technical_eligibility_not_execution` | [174](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Signing.lean#L174) | none |
| `ALLIS.ProductionClosure.Signing.technical_eligibility_not_activation` | [177](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Signing.lean#L177) | propext |
| `ALLIS.ProductionClosure.Signing.fixture_two_distinct_roles_can_invoke` | [192](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Signing.lean#L192) | none |
| `ALLIS.ProductionClosure.Signing.fixture_failed_revalidation_burns_claim` | [198](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Signing.lean#L198) | none |

### `ALLIS.ProductionClosure.Storage`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.ProductionClosure.Storage.gate_exact_identities` | [71](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Storage.lean#L71) | propext |
| `ALLIS.ProductionClosure.Storage.gate_exact_epoch` | [80](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Storage.lean#L80) | propext |
| `ALLIS.ProductionClosure.Storage.parent_drift_denied` | [85](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Storage.lean#L85) | propext |
| `ALLIS.ProductionClosure.Storage.database_drift_denied` | [89](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Storage.lean#L89) | propext |
| `ALLIS.ProductionClosure.Storage.wal_drift_denied` | [93](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Storage.lean#L93) | propext |
| `ALLIS.ProductionClosure.Storage.shm_drift_denied` | [97](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Storage.lean#L97) | propext |
| `ALLIS.ProductionClosure.Storage.stale_epoch_denied` | [101](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Storage.lean#L101) | propext |
| `ALLIS.ProductionClosure.Storage.sibling_drift_denied` | [105](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Storage.lean#L105) | propext |
| `ALLIS.ProductionClosure.Storage.sidecar_policy_denied` | [109](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Storage.lean#L109) | propext |
| `ALLIS.ProductionClosure.Storage.alias_denied` | [113](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Storage.lean#L113) | propext |
| `ALLIS.ProductionClosure.Storage.writable_reader_denied` | [117](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Storage.lean#L117) | propext |
| `ALLIS.ProductionClosure.Storage.missing_reader_authority_denied` | [121](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Storage.lean#L121) | propext |
| `ALLIS.ProductionClosure.Storage.missing_writer_authority_denied` | [125](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Storage.lean#L125) | propext |
| `ALLIS.ProductionClosure.Storage.lost_writer_anchor_denied` | [129](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Storage.lean#L129) | propext |
| `ALLIS.ProductionClosure.Storage.unstable_reader_anchor_denied` | [133](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Storage.lean#L133) | propext |
| `ALLIS.ProductionClosure.Storage.stale_restart_denied` | [137](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Storage.lean#L137) | propext |
| `ALLIS.ProductionClosure.Storage.ledger_snapshot_denied` | [141](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Storage.lean#L141) | propext |
| `ALLIS.ProductionClosure.Storage.begin_requires_both` | [150](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Storage.lean#L150) | propext |
| `ALLIS.ProductionClosure.Storage.begin_consumes` | [158](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Storage.lean#L158) | propext |
| `ALLIS.ProductionClosure.Storage.finish_requires_both` | [171](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Storage.lean#L171) | propext |
| `ALLIS.ProductionClosure.Storage.finish_drift_denied` | [180](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Storage.lean#L180) | propext |
| `ALLIS.ProductionClosure.Storage.finish_preserves_custody` | [186](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Storage.lean#L186) | propext |
| `ALLIS.ProductionClosure.Storage.finish_clears_pending` | [192](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Storage.lean#L192) | propext |
| `ALLIS.ProductionClosure.Storage.admitted_trace_cannot_reclaim` | [201](../source/r0222/sources/full-project/ALLIS/ProductionClosure/Storage.lean#L201) | propext |

### `ALLIS.ProductionClosure.System`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.ProductionClosure.System.read_begin_state` | [78](../source/r0222/sources/full-project/ALLIS/ProductionClosure/System.lean#L78) | propext |
| `ALLIS.ProductionClosure.System.read_finish_config` | [94](../source/r0222/sources/full-project/ALLIS/ProductionClosure/System.lean#L94) | propext |
| `ALLIS.ProductionClosure.System.sign_begin_requires_claim` | [100](../source/r0222/sources/full-project/ALLIS/ProductionClosure/System.lean#L100) | propext |
| `ALLIS.ProductionClosure.System.preserves_refl` | [114](../source/r0222/sources/full-project/ALLIS/ProductionClosure/System.lean#L114) | none |
| `ALLIS.ProductionClosure.System.preserves_trans` | [117](../source/r0222/sources/full-project/ALLIS/ProductionClosure/System.lean#L117) | none |
| `ALLIS.ProductionClosure.System.step_preserves` | [121](../source/r0222/sources/full-project/ALLIS/ProductionClosure/System.lean#L121) | Quot.sound, propext |
| `ALLIS.ProductionClosure.System.trace_preserves` | [155](../source/r0222/sources/full-project/ALLIS/ProductionClosure/System.lean#L155) | Quot.sound, propext |
| `ALLIS.ProductionClosure.System.trace_no_second_claim` | [162](../source/r0222/sources/full-project/ALLIS/ProductionClosure/System.lean#L162) | Quot.sound, propext |
| `ALLIS.ProductionClosure.System.trace_revoked_claim_denied` | [167](../source/r0222/sources/full-project/ALLIS/ProductionClosure/System.lean#L167) | Quot.sound, propext |
| `ALLIS.ProductionClosure.System.trace_used_role_denied` | [172](../source/r0222/sources/full-project/ALLIS/ProductionClosure/System.lean#L172) | Quot.sound, propext |
| `ALLIS.ProductionClosure.System.trace_epoch_monotone` | [178](../source/r0222/sources/full-project/ALLIS/ProductionClosure/System.lean#L178) | Quot.sound, propext |
| `ALLIS.ProductionClosure.System.deployment_clears_both` | [182](../source/r0222/sources/full-project/ALLIS/ProductionClosure/System.lean#L182) | propext |
| `ALLIS.ProductionClosure.System.revoke_clears_both` | [190](../source/r0222/sources/full-project/ALLIS/ProductionClosure/System.lean#L190) | propext |
| `ALLIS.ProductionClosure.System.recovery_clears_both` | [195](../source/r0222/sources/full-project/ALLIS/ProductionClosure/System.lean#L195) | propext |
| `ALLIS.ProductionClosure.System.output_requires_binding_storage` | [200](../source/r0222/sources/full-project/ALLIS/ProductionClosure/System.lean#L200) | propext |
| `ALLIS.ProductionClosure.System.revoked_signing_denied` | [208](../source/r0222/sources/full-project/ALLIS/ProductionClosure/System.lean#L208) | propext |
| `ALLIS.ProductionClosure.System.wrong_payload_signing_denied` | [213](../source/r0222/sources/full-project/ALLIS/ProductionClosure/System.lean#L213) | propext |
| `ALLIS.ProductionClosure.System.signing_does_not_disclose` | [218](../source/r0222/sources/full-project/ALLIS/ProductionClosure/System.lean#L218) | propext |
| `ALLIS.ProductionClosure.System.revoked_trace_signing_denied` | [221](../source/r0222/sources/full-project/ALLIS/ProductionClosure/System.lean#L221) | Quot.sound, propext |

## Computational and cognitive models

### `ALLIS.Computational.CognitiveComposition`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Computational.CognitiveComposition.stage_exact_binding` | [78](../source/r0222/sources/full-project/ALLIS/Computational/CognitiveComposition.lean#L78) | propext |
| `ALLIS.Computational.CognitiveComposition.stage_context_required` | [84](../source/r0222/sources/full-project/ALLIS/Computational/CognitiveComposition.lean#L84) | propext |
| `ALLIS.Computational.CognitiveComposition.stage_unmatched_contract_denied` | [90](../source/r0222/sources/full-project/ALLIS/Computational/CognitiveComposition.lean#L90) | propext |
| `ALLIS.Computational.CognitiveComposition.stage_unverified_reference_denied` | [95](../source/r0222/sources/full-project/ALLIS/Computational/CognitiveComposition.lean#L95) | propext |
| `ALLIS.Computational.CognitiveComposition.stage_wrong_interaction_denied` | [100](../source/r0222/sources/full-project/ALLIS/Computational/CognitiveComposition.lean#L100) | propext |
| `ALLIS.Computational.CognitiveComposition.stage_wrong_receipt_denied` | [105](../source/r0222/sources/full-project/ALLIS/Computational/CognitiveComposition.lean#L105) | propext |
| `ALLIS.Computational.CognitiveComposition.stage_missing_use_authority` | [110](../source/r0222/sources/full-project/ALLIS/Computational/CognitiveComposition.lean#L110) | propext |
| `ALLIS.Computational.CognitiveComposition.assemble_result` | [115](../source/r0222/sources/full-project/ALLIS/Computational/CognitiveComposition.lean#L115) | propext |
| `ALLIS.Computational.CognitiveComposition.assembly_all_stages` | [125](../source/r0222/sources/full-project/ALLIS/Computational/CognitiveComposition.lean#L125) | propext |
| `ALLIS.Computational.CognitiveComposition.assembled_exact_interactions` | [134](../source/r0222/sources/full-project/ALLIS/Computational/CognitiveComposition.lean#L134) | propext |
| `ALLIS.Computational.CognitiveComposition.assembled_payloads_exact` | [146](../source/r0222/sources/full-project/ALLIS/Computational/CognitiveComposition.lean#L146) | propext |
| `ALLIS.Computational.CognitiveComposition.assembly_injective_on_success` | [155](../source/r0222/sources/full-project/ALLIS/Computational/CognitiveComposition.lean#L155) | propext |
| `ALLIS.Computational.CognitiveComposition.stale_configuration_denied` | [163](../source/r0222/sources/full-project/ALLIS/Computational/CognitiveComposition.lean#L163) | propext |
| `ALLIS.Computational.CognitiveComposition.unverified_identity_denied` | [168](../source/r0222/sources/full-project/ALLIS/Computational/CognitiveComposition.lean#L168) | propext |
| `ALLIS.Computational.CognitiveComposition.absent_assembly_authority_denied` | [173](../source/r0222/sources/full-project/ALLIS/Computational/CognitiveComposition.lean#L173) | propext |
| `ALLIS.Computational.CognitiveComposition.wrong_assembly_binding_denied` | [178](../source/r0222/sources/full-project/ALLIS/Computational/CognitiveComposition.lean#L178) | propext |
| `ALLIS.Computational.CognitiveComposition.any_failed_stage_denies_assembly` | [183](../source/r0222/sources/full-project/ALLIS/Computational/CognitiveComposition.lean#L183) | propext |
| `ALLIS.Computational.CognitiveComposition.assembly_not_jcp_authority` | [191](../source/r0222/sources/full-project/ALLIS/Computational/CognitiveComposition.lean#L191) | propext |
| `ALLIS.Computational.CognitiveComposition.equal_payload_not_cross_request` | [199](../source/r0222/sources/full-project/ALLIS/Computational/CognitiveComposition.lean#L199) | propext |

### `ALLIS.Computational.Comprehensive`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Computational.Comprehensive.preserves_refl` | [66](../source/r0222/sources/full-project/ALLIS/Computational/Comprehensive.lean#L66) | none |
| `ALLIS.Computational.Comprehensive.preserves_trans` | [69](../source/r0222/sources/full-project/ALLIS/Computational/Comprehensive.lean#L69) | none |
| `ALLIS.Computational.Comprehensive.gateway_governance_preserved` | [75](../source/r0222/sources/full-project/ALLIS/Computational/Comprehensive.lean#L75) | Quot.sound, propext |
| `ALLIS.Computational.Comprehensive.gateway_preserves` | [98](../source/r0222/sources/full-project/ALLIS/Computational/Comprehensive.lean#L98) | Quot.sound, propext |
| `ALLIS.Computational.Comprehensive.belief_preserves` | [103](../source/r0222/sources/full-project/ALLIS/Computational/Comprehensive.lean#L103) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.Comprehensive.adoption_preserves` | [113](../source/r0222/sources/full-project/ALLIS/Computational/Comprehensive.lean#L113) | Quot.sound, propext |
| `ALLIS.Computational.Comprehensive.transition_preserves` | [119](../source/r0222/sources/full-project/ALLIS/Computational/Comprehensive.lean#L119) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.Comprehensive.evolution_preserves` | [126](../source/r0222/sources/full-project/ALLIS/Computational/Comprehensive.lean#L126) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.Comprehensive.adoption_closes_and_advances` | [132](../source/r0222/sources/full-project/ALLIS/Computational/Comprehensive.lean#L132) | propext |
| `ALLIS.Computational.Comprehensive.adoption_clears_pending` | [138](../source/r0222/sources/full-project/ALLIS/Computational/Comprehensive.lean#L138) | propext |
| `ALLIS.Computational.Comprehensive.disabled_adoption_impossible` | [144](../source/r0222/sources/full-project/ALLIS/Computational/Comprehensive.lean#L144) | propext |
| `ALLIS.Computational.Comprehensive.stale_belief_write_denied` | [152](../source/r0222/sources/full-project/ALLIS/Computational/Comprehensive.lean#L152) | propext |
| `ALLIS.Computational.Comprehensive.revoked_belief_denied` | [158](../source/r0222/sources/full-project/ALLIS/Computational/Comprehensive.lean#L158) | propext |
| `ALLIS.Computational.Comprehensive.read_exact_current` | [164](../source/r0222/sources/full-project/ALLIS/Computational/Comprehensive.lean#L164) | propext |
| `ALLIS.Computational.Comprehensive.no_gateway_output_after_closed` | [174](../source/r0222/sources/full-project/ALLIS/Computational/Comprehensive.lean#L174) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.Comprehensive.no_adoption_reuse_after_mixed` | [179](../source/r0222/sources/full-project/ALLIS/Computational/Comprehensive.lean#L179) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.Comprehensive.no_revision_reuse_after_mixed` | [186](../source/r0222/sources/full-project/ALLIS/Computational/Comprehensive.lean#L186) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.Comprehensive.synthetic_admission_passes` | [216](../source/r0222/sources/full-project/ALLIS/Computational/Comprehensive.lean#L216) | none |
| `ALLIS.Computational.Comprehensive.synthetic_successful_transition` | [220](../source/r0222/sources/full-project/ALLIS/Computational/Comprehensive.lean#L220) | propext |
| `ALLIS.Computational.Comprehensive.disabled_dgm_does_not_freeze_composition` | [234](../source/r0222/sources/full-project/ALLIS/Computational/Comprehensive.lean#L234) | propext |

### `ALLIS.Computational.DGM`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Computational.DGM.success_original_application` | [112](../source/r0222/sources/full-project/ALLIS/Computational/DGM.lean#L112) | propext |
| `ALLIS.Computational.DGM.success_target_safety` | [117](../source/r0222/sources/full-project/ALLIS/Computational/DGM.lean#L117) | propext |
| `ALLIS.Computational.DGM.success_exact_content` | [123](../source/r0222/sources/full-project/ALLIS/Computational/DGM.lean#L123) | propext |
| `ALLIS.Computational.DGM.success_fresh` | [132](../source/r0222/sources/full-project/ALLIS/Computational/DGM.lean#L132) | propext |
| `ALLIS.Computational.DGM.success_spent_exact` | [138](../source/r0222/sources/full-project/ALLIS/Computational/DGM.lean#L138) | propext |
| `ALLIS.Computational.DGM.success_spends` | [144](../source/r0222/sources/full-project/ALLIS/Computational/DGM.lean#L144) | propext |
| `ALLIS.Computational.DGM.success_epoch` | [149](../source/r0222/sources/full-project/ALLIS/Computational/DGM.lean#L149) | propext |
| `ALLIS.Computational.DGM.success_preserves_governance` | [156](../source/r0222/sources/full-project/ALLIS/Computational/DGM.lean#L156) | Quot.sound, propext |
| `ALLIS.Computational.DGM.success_clears_pending` | [162](../source/r0222/sources/full-project/ALLIS/Computational/DGM.lean#L162) | propext |
| `ALLIS.Computational.DGM.success_binds_evidence` | [172](../source/r0222/sources/full-project/ALLIS/Computational/DGM.lean#L172) | propext |
| `ALLIS.Computational.DGM.success_requires_lean` | [180](../source/r0222/sources/full-project/ALLIS/Computational/DGM.lean#L180) | propext |
| `ALLIS.Computational.DGM.success_requires_dependencies` | [185](../source/r0222/sources/full-project/ALLIS/Computational/DGM.lean#L185) | propext |
| `ALLIS.Computational.DGM.failed_connector_denies` | [190](../source/r0222/sources/full-project/ALLIS/Computational/DGM.lean#L190) | propext |
| `ALLIS.Computational.DGM.missing_lean_denies` | [199](../source/r0222/sources/full-project/ALLIS/Computational/DGM.lean#L199) | propext |
| `ALLIS.Computational.DGM.lower_score_denies` | [208](../source/r0222/sources/full-project/ALLIS/Computational/DGM.lean#L208) | propext |
| `ALLIS.Computational.DGM.spent_denies_adoption` | [215](../source/r0222/sources/full-project/ALLIS/Computational/DGM.lean#L215) | propext |
| `ALLIS.Computational.DGM.transition_preserves_spent` | [222](../source/r0222/sources/full-project/ALLIS/Computational/DGM.lean#L222) | propext |
| `ALLIS.Computational.DGM.transition_preserves_governance` | [228](../source/r0222/sources/full-project/ALLIS/Computational/DGM.lean#L228) | Quot.sound, propext |
| `ALLIS.Computational.DGM.evolution_preserves_spent` | [234](../source/r0222/sources/full-project/ALLIS/Computational/DGM.lean#L234) | propext |
| `ALLIS.Computational.DGM.evolution_preserves_governance` | [240](../source/r0222/sources/full-project/ALLIS/Computational/DGM.lean#L240) | Quot.sound, propext |
| `ALLIS.Computational.DGM.evolution_no_reuse` | [246](../source/r0222/sources/full-project/ALLIS/Computational/DGM.lean#L246) | propext |
| `ALLIS.Computational.DGM.disabled_transition_stutters` | [255](../source/r0222/sources/full-project/ALLIS/Computational/DGM.lean#L255) | propext |
| `ALLIS.Computational.DGM.disabled_evolution_stutters` | [264](../source/r0222/sources/full-project/ALLIS/Computational/DGM.lean#L264) | propext |

### `ALLIS.Computational.DualCortex`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Computational.DualCortex.path_exact_binding` | [71](../source/r0222/sources/full-project/ALLIS/Computational/DualCortex.lean#L71) | propext |
| `ALLIS.Computational.DualCortex.path_context_required` | [77](../source/r0222/sources/full-project/ALLIS/Computational/DualCortex.lean#L77) | propext |
| `ALLIS.Computational.DualCortex.wrong_input_denied` | [83](../source/r0222/sources/full-project/ALLIS/Computational/DualCortex.lean#L83) | propext |
| `ALLIS.Computational.DualCortex.unqualified_transform_denied` | [88](../source/r0222/sources/full-project/ALLIS/Computational/DualCortex.lean#L88) | propext |
| `ALLIS.Computational.DualCortex.both_paths_required` | [93](../source/r0222/sources/full-project/ALLIS/Computational/DualCortex.lean#L93) | propext |
| `ALLIS.Computational.DualCortex.joined_requires_assembly` | [101](../source/r0222/sources/full-project/ALLIS/Computational/DualCortex.lean#L101) | propext |
| `ALLIS.Computational.DualCortex.joined_exact_paths` | [116](../source/r0222/sources/full-project/ALLIS/Computational/DualCortex.lean#L116) | propext |
| `ALLIS.Computational.DualCortex.failed_assembly_denies_rejoin` | [131](../source/r0222/sources/full-project/ALLIS/Computational/DualCortex.lean#L131) | propext |
| `ALLIS.Computational.DualCortex.missing_rejoin_authority_denied` | [138](../source/r0222/sources/full-project/ALLIS/Computational/DualCortex.lean#L138) | propext |
| `ALLIS.Computational.DualCortex.stale_configuration_denies_rejoin` | [145](../source/r0222/sources/full-project/ALLIS/Computational/DualCortex.lean#L145) | propext |
| `ALLIS.Computational.DualCortex.exchange_twice` | [156](../source/r0222/sources/full-project/ALLIS/Computational/DualCortex.lean#L156) | none |
| `ALLIS.Computational.DualCortex.exchange_injective` | [160](../source/r0222/sources/full-project/ALLIS/Computational/DualCortex.lean#L160) | none |
| `ALLIS.Computational.DualCortex.exchange_naturality` | [168](../source/r0222/sources/full-project/ALLIS/Computational/DualCortex.lean#L168) | none |
| `ALLIS.Computational.DualCortex.exchange_fixed_iff` | [173](../source/r0222/sources/full-project/ALLIS/Computational/DualCortex.lean#L173) | none |

### `ALLIS.Computational.GBIM`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Computational.GBIM.admitted_exact_lineage` | [95](../source/r0222/sources/full-project/ALLIS/Computational/GBIM.lean#L95) | propext |
| `ALLIS.Computational.GBIM.wrong_predecessor_denied` | [101](../source/r0222/sources/full-project/ALLIS/Computational/GBIM.lean#L101) | propext |
| `ALLIS.Computational.GBIM.wrong_revision_denied` | [105](../source/r0222/sources/full-project/ALLIS/Computational/GBIM.lean#L105) | propext |
| `ALLIS.Computational.GBIM.wrong_key_denied` | [109](../source/r0222/sources/full-project/ALLIS/Computational/GBIM.lean#L109) | propext |
| `ALLIS.Computational.GBIM.ungrounded_denied` | [113](../source/r0222/sources/full-project/ALLIS/Computational/GBIM.lean#L113) | propext |
| `ALLIS.Computational.GBIM.evidence_substitution_denied` | [117](../source/r0222/sources/full-project/ALLIS/Computational/GBIM.lean#L117) | propext |
| `ALLIS.Computational.GBIM.stale_write_denied` | [121](../source/r0222/sources/full-project/ALLIS/Computational/GBIM.lean#L121) | propext |
| `ALLIS.Computational.GBIM.revoked_write_denied` | [125](../source/r0222/sources/full-project/ALLIS/Computational/GBIM.lean#L125) | propext |
| `ALLIS.Computational.GBIM.unauthorized_write_denied` | [129](../source/r0222/sources/full-project/ALLIS/Computational/GBIM.lean#L129) | propext |
| `ALLIS.Computational.GBIM.accepted_append` | [133](../source/r0222/sources/full-project/ALLIS/Computational/GBIM.lean#L133) | propext |
| `ALLIS.Computational.GBIM.step_key` | [138](../source/r0222/sources/full-project/ALLIS/Computational/GBIM.lean#L138) | propext |
| `ALLIS.Computational.GBIM.step_retains_history` | [142](../source/r0222/sources/full-project/ALLIS/Computational/GBIM.lean#L142) | propext |
| `ALLIS.Computational.GBIM.trace_retains_history` | [149](../source/r0222/sources/full-project/ALLIS/Computational/GBIM.lean#L149) | propext |
| `ALLIS.Computational.GBIM.trace_key` | [157](../source/r0222/sources/full-project/ALLIS/Computational/GBIM.lean#L157) | propext |
| `ALLIS.Computational.GBIM.no_immediate_revision_replay` | [164](../source/r0222/sources/full-project/ALLIS/Computational/GBIM.lean#L164) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.GBIM.retracted_not_read` | [173](../source/r0222/sources/full-project/ALLIS/Computational/GBIM.lean#L173) | propext |
| `ALLIS.Computational.GBIM.independent_read_authority` | [177](../source/r0222/sources/full-project/ALLIS/Computational/GBIM.lean#L177) | propext |
| `ALLIS.Computational.GBIM.read_exact_current` | [181](../source/r0222/sources/full-project/ALLIS/Computational/GBIM.lean#L181) | propext |
| `ALLIS.Computational.GBIM.step_length_monotone` | [193](../source/r0222/sources/full-project/ALLIS/Computational/GBIM.lean#L193) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.GBIM.trace_length_monotone` | [200](../source/r0222/sources/full-project/ALLIS/Computational/GBIM.lean#L200) | Classical.choice, Quot.sound, propext |
| `ALLIS.Computational.GBIM.no_replay_after_trace` | [208](../source/r0222/sources/full-project/ALLIS/Computational/GBIM.lean#L208) | Classical.choice, Quot.sound, propext |

### `ALLIS.Computational.GatewayLifecycle`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Computational.GatewayLifecycle.prepare_requires_rejoin` | [145](../source/r0222/sources/full-project/ALLIS/Computational/GatewayLifecycle.lean#L145) | propext |
| `ALLIS.Computational.GatewayLifecycle.prepare_exact_identity` | [161](../source/r0222/sources/full-project/ALLIS/Computational/GatewayLifecycle.lean#L161) | propext |
| `ALLIS.Computational.GatewayLifecycle.wrong_context_denied` | [171](../source/r0222/sources/full-project/ALLIS/Computational/GatewayLifecycle.lean#L171) | propext |
| `ALLIS.Computational.GatewayLifecycle.missing_stage_authority_denied` | [175](../source/r0222/sources/full-project/ALLIS/Computational/GatewayLifecycle.lean#L175) | propext |
| `ALLIS.Computational.GatewayLifecycle.evaluation_exact_binding` | [179](../source/r0222/sources/full-project/ALLIS/Computational/GatewayLifecycle.lean#L179) | propext |
| `ALLIS.Computational.GatewayLifecycle.evaluated_requires_policy` | [184](../source/r0222/sources/full-project/ALLIS/Computational/GatewayLifecycle.lean#L184) | propext |
| `ALLIS.Computational.GatewayLifecycle.emit_requires_evaluation` | [189](../source/r0222/sources/full-project/ALLIS/Computational/GatewayLifecycle.lean#L189) | propext |
| `ALLIS.Computational.GatewayLifecycle.emission_exact_receipt` | [203](../source/r0222/sources/full-project/ALLIS/Computational/GatewayLifecycle.lean#L203) | propext |
| `ALLIS.Computational.GatewayLifecycle.missing_emission_authority_denied` | [209](../source/r0222/sources/full-project/ALLIS/Computational/GatewayLifecycle.lean#L209) | propext |
| `ALLIS.Computational.GatewayLifecycle.stale_evaluation_denied` | [213](../source/r0222/sources/full-project/ALLIS/Computational/GatewayLifecycle.lean#L213) | propext |
| `ALLIS.Computational.GatewayLifecycle.revoked_emission_denied` | [218](../source/r0222/sources/full-project/ALLIS/Computational/GatewayLifecycle.lean#L218) | propext |
| `ALLIS.Computational.GatewayLifecycle.emit_attempt_closes` | [222](../source/r0222/sources/full-project/ALLIS/Computational/GatewayLifecycle.lean#L222) | propext |
| `ALLIS.Computational.GatewayLifecycle.invalidation_closes` | [225](../source/r0222/sources/full-project/ALLIS/Computational/GatewayLifecycle.lean#L225) | propext |
| `ALLIS.Computational.GatewayLifecycle.closed_step` | [229](../source/r0222/sources/full-project/ALLIS/Computational/GatewayLifecycle.lean#L229) | propext |
| `ALLIS.Computational.GatewayLifecycle.closed_trace` | [237](../source/r0222/sources/full-project/ALLIS/Computational/GatewayLifecycle.lean#L237) | propext |
| `ALLIS.Computational.GatewayLifecycle.closed_no_output` | [245](../source/r0222/sources/full-project/ALLIS/Computational/GatewayLifecycle.lean#L245) | propext |
| `ALLIS.Computational.GatewayLifecycle.no_repeat_after_emit` | [249](../source/r0222/sources/full-project/ALLIS/Computational/GatewayLifecycle.lean#L249) | propext |
| `ALLIS.Computational.GatewayLifecycle.governance_delegated` | [254](../source/r0222/sources/full-project/ALLIS/Computational/GatewayLifecycle.lean#L254) | propext |
| `ALLIS.Computational.GatewayLifecycle.stage_from_empty` | [257](../source/r0222/sources/full-project/ALLIS/Computational/GatewayLifecycle.lean#L257) | propext |
| `ALLIS.Computational.GatewayLifecycle.evaluate_from_staged` | [263](../source/r0222/sources/full-project/ALLIS/Computational/GatewayLifecycle.lean#L263) | propext |
| `ALLIS.Computational.GatewayLifecycle.failed_evaluation_closes` | [269](../source/r0222/sources/full-project/ALLIS/Computational/GatewayLifecycle.lean#L269) | propext |
| `ALLIS.Computational.GatewayLifecycle.emitted_live_and_authorized` | [275](../source/r0222/sources/full-project/ALLIS/Computational/GatewayLifecycle.lean#L275) | propext |

### `ALLIS.R16A.CivicBinding`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.R16A.unbound_accepts_any_inputs` | [46](../source/r0222/sources/full-project/ALLIS/R16A/CivicBinding.lean#L46) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16A.admitted_compose` | [52](../source/r0222/sources/full-project/ALLIS/R16A/CivicBinding.lean#L52) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16A.bound_exact` | [59](../source/r0222/sources/full-project/ALLIS/R16A/CivicBinding.lean#L59) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16A.composition_result_exact` | [65](../source/r0222/sources/full-project/ALLIS/R16A/CivicBinding.lean#L65) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16A.same_evidence_unique_inputs` | [73](../source/r0222/sources/full-project/ALLIS/R16A/CivicBinding.lean#L73) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16A.people_substitution_denied` | [80](../source/r0222/sources/full-project/ALLIS/R16A/CivicBinding.lean#L80) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16A.stale_configuration_denied` | [87](../source/r0222/sources/full-project/ALLIS/R16A/CivicBinding.lean#L87) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16A.zero_time_erases_people` | [97](../source/r0222/sources/full-project/ALLIS/R16A/CivicBinding.lean#L97) | Classical.choice, Quot.sound, propext |

### `ALLIS.R16B.StateCoordinates`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.R16B.finite_chart_complete` | [23](../source/r0222/sources/full-project/ALLIS/R16B/StateCoordinates.lean#L23) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16B.finite_chart_dimension` | [26](../source/r0222/sources/full-project/ALLIS/R16B/StateCoordinates.lean#L26) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16B.fillZero_is_completion` | [29](../source/r0222/sources/full-project/ALLIS/R16B/StateCoordinates.lean#L29) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16B.total_observations_unique` | [34](../source/r0222/sources/full-project/ALLIS/R16B/StateCoordinates.lean#L34) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16B.missing_coordinate_two_completions` | [41](../source/r0222/sources/full-project/ALLIS/R16B/StateCoordinates.lean#L41) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16B.zero_fill_not_injective` | [55](../source/r0222/sources/full-project/ALLIS/R16B/StateCoordinates.lean#L55) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16B.restriction_preserves_completion` | [64](../source/r0222/sources/full-project/ALLIS/R16B/StateCoordinates.lean#L64) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16B.restriction_idempotent` | [72](../source/r0222/sources/full-project/ALLIS/R16B/StateCoordinates.lean#L72) | Classical.choice, Quot.sound, propext |

### `ALLIS.R16C.PartialEvolution`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.R16C.translate_none_iff` | [15](../source/r0222/sources/full-project/ALLIS/R16C/PartialEvolution.lean#L15) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16C.translate_completion_iff` | [19](../source/r0222/sources/full-project/ALLIS/R16C/PartialEvolution.lean#L19) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16C.translate_exact_image` | [33](../source/r0222/sources/full-project/ALLIS/R16C/PartialEvolution.lean#L33) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16C.score_agrees_when_missing_zero` | [49](../source/r0222/sources/full-project/ALLIS/R16C/PartialEvolution.lean#L49) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16C.missing_active_score_ambiguity` | [60](../source/r0222/sources/full-project/ALLIS/R16C/PartialEvolution.lean#L60) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16C.integer_score_cast` | [89](../source/r0222/sources/full-project/ALLIS/R16C/PartialEvolution.lean#L89) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16C.step_translates_completion` | [93](../source/r0222/sources/full-project/ALLIS/R16C/PartialEvolution.lean#L93) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16C.step_score_determined` | [104](../source/r0222/sources/full-project/ALLIS/R16C/PartialEvolution.lean#L104) | Classical.choice, Quot.sound, propext |

### `ALLIS.R16D.ThresholdCognition`

| Theorem | Line | Axioms used |
|---|---:|---|
| `_private.ALLIS.R16D.ThresholdCognition.0.ALLIS.R16D.true_iff` | [32](../source/r0222/sources/full-project/ALLIS/R16D/ThresholdCognition.lean#L32) | Classical.choice, Quot.sound, propext |
| `_private.ALLIS.R16D.ThresholdCognition.0.ALLIS.R16D.false_iff` | [37](../source/r0222/sources/full-project/ALLIS/R16D/ThresholdCognition.lean#L37) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16D.score_reaches_every_value` | [46](../source/r0222/sources/full-project/ALLIS/R16D/ThresholdCognition.lean#L46) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16D.active_missing_ambiguous` | [77](../source/r0222/sources/full-project/ALLIS/R16D/ThresholdCognition.lean#L77) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16D.determined_score_verdict` | [90](../source/r0222/sources/full-project/ALLIS/R16D/ThresholdCognition.lean#L90) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16D.score_support_sound` | [127](../source/r0222/sources/full-project/ALLIS/R16D/ThresholdCognition.lean#L127) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16D.score_refute_sound` | [135](../source/r0222/sources/full-project/ALLIS/R16D/ThresholdCognition.lean#L135) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16D.review_mismatched_claim_conflict` | [167](../source/r0222/sources/full-project/ALLIS/R16D/ThresholdCognition.lean#L167) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16D.review_active_missing_ambiguous` | [174](../source/r0222/sources/full-project/ALLIS/R16D/ThresholdCognition.lean#L174) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16D.review_support_sound` | [184](../source/r0222/sources/full-project/ALLIS/R16D/ThresholdCognition.lean#L184) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16D.review_refute_sound` | [199](../source/r0222/sources/full-project/ALLIS/R16D/ThresholdCognition.lean#L199) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16D.failed_rejoin_withheld` | [220](../source/r0222/sources/full-project/ALLIS/R16D/ThresholdCognition.lean#L220) | Classical.choice, Quot.sound, propext |

### `ALLIS.R16E.ExecutableThreshold`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.R16E.lift_missing_iff` | [23](../source/r0222/sources/full-project/ALLIS/R16E/ExecutableThreshold.lean#L23) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16E.lift_score` | [27](../source/r0222/sources/full-project/ALLIS/R16E/ExecutableThreshold.lean#L27) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16E.lift_holds_iff` | [36](../source/r0222/sources/full-project/ALLIS/R16E/ExecutableThreshold.lean#L36) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16E.executable_refines` | [43](../source/r0222/sources/full-project/ALLIS/R16E/ExecutableThreshold.lean#L43) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16E.executable_support_sound` | [73](../source/r0222/sources/full-project/ALLIS/R16E/ExecutableThreshold.lean#L73) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16E.executable_refute_sound` | [80](../source/r0222/sources/full-project/ALLIS/R16E/ExecutableThreshold.lean#L80) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16E.executable_active_missing` | [87](../source/r0222/sources/full-project/ALLIS/R16E/ExecutableThreshold.lean#L87) | Classical.choice, Quot.sound, propext |

### `ALLIS.R16F.ExecutableReview`

| Theorem | Line | Axioms used |
|---|---:|---|
| `_private.ALLIS.R16F.ExecutableReview.0.ALLIS.R16F.option_cast_injective` | [26](../source/r0222/sources/full-project/ALLIS/R16F/ExecutableReview.lean#L26) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16F.same_claim_iff` | [39](../source/r0222/sources/full-project/ALLIS/R16F/ExecutableReview.lean#L39) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16F.executable_review_refines` | [92](../source/r0222/sources/full-project/ALLIS/R16F/ExecutableReview.lean#L92) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16F.rejoin_lift` | [118](../source/r0222/sources/full-project/ALLIS/R16F/ExecutableReview.lean#L118) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16F.after_rejoin_refines` | [132](../source/r0222/sources/full-project/ALLIS/R16F/ExecutableReview.lean#L132) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16F.failed_rejoin_withheld` | [143](../source/r0222/sources/full-project/ALLIS/R16F/ExecutableReview.lean#L143) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16F.mismatch_conflict` | [152](../source/r0222/sources/full-project/ALLIS/R16F/ExecutableReview.lean#L152) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16F.review_support_sound` | [158](../source/r0222/sources/full-project/ALLIS/R16F/ExecutableReview.lean#L158) | Classical.choice, Quot.sound, propext |
| `ALLIS.R16F.review_refute_sound` | [167](../source/r0222/sources/full-project/ALLIS/R16F/ExecutableReview.lean#L167) | Classical.choice, Quot.sound, propext |

## How one question is answered

### `LiveTurn`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.LiveTurn.step_within` | [40](../source/r0222/sources/live-turn/LiveTurn.lean#L40) | Quot.sound, propext |
| `ALLIS.LiveTurn.lanes_never_overfull` | [47](../source/r0222/sources/live-turn/LiveTurn.lean#L47) | Quot.sound, propext |
| `ALLIS.LiveTurn.at_most_one_model_on_the_card` | [54](../source/r0222/sources/live-turn/LiveTurn.lean#L54) | Quot.sound, propext |
| `ALLIS.LiveTurn.at_most_two_models_on_the_processor` | [57](../source/r0222/sources/live-turn/LiveTurn.lean#L57) | Quot.sound, propext |
| `ALLIS.LiveTurn.never_asked_without_permission` | [72](../source/r0222/sources/live-turn/LiveTurn.lean#L72) | none |
| `ALLIS.LiveTurn.used_answer_was_permitted_twice` | [75](../source/r0222/sources/live-turn/LiveTurn.lean#L75) | propext |
| `ALLIS.LiveTurn.permission_lost_means_no_answer` | [82](../source/r0222/sources/live-turn/LiveTurn.lean#L82) | propext |
| `ALLIS.LiveTurn.writer_receives_all_21` | [94](../source/r0222/sources/live-turn/LiveTurn.lean#L94) | Quot.sound, propext |
| `ALLIS.LiveTurn.missing_model_means_no_final_answer` | [105](../source/r0222/sources/live-turn/LiveTurn.lean#L105) | Quot.sound, propext |
| `ALLIS.LiveTurn.line_never_too_long` | [121](../source/r0222/sources/live-turn/LiveTurn.lean#L121) | Quot.sound, propext |
| `ALLIS.LiveTurn.joining_keeps_the_order` | [126](../source/r0222/sources/live-turn/LiveTurn.lean#L126) | propext |
| `ALLIS.LiveTurn.first_in_line_stays_first` | [132](../source/r0222/sources/live-turn/LiveTurn.lean#L132) | propext |
| `ALLIS.LiveTurn.only_the_owner_sees_the_answer` | [140](../source/r0222/sources/live-turn/LiveTurn.lean#L140) | none |
| `ALLIS.LiveTurn.hold_is_kept` | [160](../source/r0222/sources/live-turn/LiveTurn.lean#L160) | none |
| `ALLIS.LiveTurn.an_unfinished_answer_holds` | [165](../source/r0222/sources/live-turn/LiveTurn.lean#L165) | Quot.sound, propext |

## Supporting mathematical models

### `ALLISAuthorization`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.missing_receipt_denied` | [36](../source/r0222/sources/full-project/ALLISAuthorization.lean#L36) | none |
| `ALLIS.other_subject_denied` | [43](../source/r0222/sources/full-project/ALLISAuthorization.lean#L43) | none |
| `ALLIS.subject_signature_required` | [58](../source/r0222/sources/full-project/ALLISAuthorization.lean#L58) | none |
| `ALLIS.guardian_signature_required` | [69](../source/r0222/sources/full-project/ALLISAuthorization.lean#L69) | none |
| `ALLIS.authorized_receipt_requirements` | [81](../source/r0222/sources/full-project/ALLISAuthorization.lean#L81) | none |

### `Adaptive`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Q7G.read_exact` | [22](../source/r0222/sources/full-project/Adaptive.lean#L22) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7G.unverified_direct` | [36](../source/r0222/sources/full-project/Adaptive.lean#L36) | propext |
| `ALLIS.Q7G.estimate_fallback` | [40](../source/r0222/sources/full-project/Adaptive.lean#L40) | propext |
| `ALLIS.Q7G.choose_exact` | [45](../source/r0222/sources/full-project/Adaptive.lean#L45) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7G.evolve_exact` | [61](../source/r0222/sources/full-project/Adaptive.lean#L61) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7G.start_relation` | [77](../source/r0222/sources/full-project/Adaptive.lean#L77) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7G.adaptive_success` | [93](../source/r0222/sources/full-project/Adaptive.lean#L93) | propext |
| `ALLIS.Q7G.adaptive_transition` | [102](../source/r0222/sources/full-project/Adaptive.lean#L102) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7G.adaptive_source` | [109](../source/r0222/sources/full-project/Adaptive.lean#L109) | propext |
| `ALLIS.Q7G.adaptive_stale` | [116](../source/r0222/sources/full-project/Adaptive.lean#L116) | propext |
| `ALLIS.Q7G.adaptive_revoked` | [120](../source/r0222/sources/full-project/Adaptive.lean#L120) | propext |
| `ALLIS.Q7G.adaptive_unauthorized` | [124](../source/r0222/sources/full-project/Adaptive.lean#L124) | propext |
| `ALLIS.Q7G.view_relation` | [132](../source/r0222/sources/full-project/Adaptive.lean#L132) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7G.view_score` | [138](../source/r0222/sources/full-project/Adaptive.lean#L138) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7G.canonical_gauge_score` | [143](../source/r0222/sources/full-project/Adaptive.lean#L143) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7G.query_exact` | [158](../source/r0222/sources/full-project/Adaptive.lean#L158) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7G.query_unauthorized` | [168](../source/r0222/sources/full-project/Adaptive.lean#L168) | Classical.choice, Quot.sound, propext |

### `AmendmentTransition`

| Theorem | Line | Axioms used |
|---|---:|---|
| `_private.AmendmentTransition.0.ALLIS.R0222.AmendmentTransition.and_false_kernel` | [37](../source/r0222/sources/full-project/AmendmentTransition.lean#L37) | none |
| `ALLIS.R0222.AmendmentTransition.no_amendment_without_issuer` | [41](../source/r0222/sources/full-project/AmendmentTransition.lean#L41) | none |
| `ALLIS.R0222.AmendmentTransition.guardian_denial_blocks_amendment` | [48](../source/r0222/sources/full-project/AmendmentTransition.lean#L48) | none |
| `ALLIS.R0222.AmendmentTransition.revocation_blocks_amendment` | [55](../source/r0222/sources/full-project/AmendmentTransition.lean#L55) | none |
| `ALLIS.R0222.AmendmentTransition.no_production_without_amendment` | [62](../source/r0222/sources/full-project/AmendmentTransition.lean#L62) | none |
| `ALLIS.R0222.AmendmentTransition.no_production_without_connected_acceptance` | [69](../source/r0222/sources/full-project/AmendmentTransition.lean#L69) | none |
| `ALLIS.R0222.AmendmentTransition.no_production_without_persistent_adoption` | [76](../source/r0222/sources/full-project/AmendmentTransition.lean#L76) | none |
| `ALLIS.R0222.AmendmentTransition.recovery_interlock_blocks_production` | [83](../source/r0222/sources/full-project/AmendmentTransition.lean#L83) | none |
| `ALLIS.R0222.AmendmentTransition.guardian_denial_blocks_production` | [90](../source/r0222/sources/full-project/AmendmentTransition.lean#L90) | none |

### `Approximation`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Q6C.sum_abs_bound` | [16](../source/r0222/sources/full-project/Approximation.lean#L16) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6C.dot_comm` | [25](../source/r0222/sources/full-project/Approximation.lean#L25) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6C.dot_sub_left` | [28](../source/r0222/sources/full-project/Approximation.lean#L28) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6C.dot_error_bound` | [32](../source/r0222/sources/full-project/Approximation.lean#L32) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6C.uniform_error_bound` | [37](../source/r0222/sources/full-project/Approximation.lean#L37) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6C.uniform_dot_error` | [50](../source/r0222/sources/full-project/Approximation.lean#L50) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6C.dot_two_sided_error` | [56](../source/r0222/sources/full-project/Approximation.lean#L56) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6C.strict_order_of_margin` | [69](../source/r0222/sources/full-project/Approximation.lean#L69) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6C.threshold_accept_sound` | [76](../source/r0222/sources/full-project/Approximation.lean#L76) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6C.threshold_reject_sound` | [82](../source/r0222/sources/full-project/Approximation.lean#L82) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6C.touching_margin_tie` | [88](../source/r0222/sources/full-project/Approximation.lean#L88) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6C.factorized_score_error` | [97](../source/r0222/sources/full-project/Approximation.lean#L97) | Classical.choice, Quot.sound, propext |

### `CachedCertificate`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Q6G.cached_budget_eq` | [28](../source/r0222/sources/full-project/CachedCertificate.lean#L28) | propext |
| `ALLIS.Q6G.cached_budget_nonneg` | [32](../source/r0222/sources/full-project/CachedCertificate.lean#L32) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6G.cached_error` | [37](../source/r0222/sources/full-project/CachedCertificate.lean#L37) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6G.residual_reference_exact` | [46](../source/r0222/sources/full-project/CachedCertificate.lean#L46) | propext |
| `ALLIS.Q6G.cached_decision_eq` | [56](../source/r0222/sources/full-project/CachedCertificate.lean#L56) | Quot.sound, propext |
| `ALLIS.Q6G.cached_decision_correct` | [60](../source/r0222/sources/full-project/CachedCertificate.lean#L60) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6G.unauthorized_cached` | [67](../source/r0222/sources/full-project/CachedCertificate.lean#L67) | propext |
| `ALLIS.Q6G.cached_break_even` | [77](../source/r0222/sources/full-project/CachedCertificate.lean#L77) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6G.all_fallback_no_saving` | [82](../source/r0222/sources/full-project/CachedCertificate.lean#L82) | Quot.sound, propext |

### `Certificate`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Q6F.vectorMass_nonneg` | [21](../source/r0222/sources/full-project/Certificate.lean#L21) | Quot.sound, propext |
| `ALLIS.Q6F.termMass_nonneg` | [26](../source/r0222/sources/full-project/Certificate.lean#L26) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6F.stateMass_nonneg` | [31](../source/r0222/sources/full-project/Certificate.lean#L31) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6F.dot_mass_bound` | [36](../source/r0222/sources/full-project/Certificate.lean#L36) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6F.pair_mass_bound` | [58](../source/r0222/sources/full-project/Certificate.lean#L58) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6F.scoreAgainst_bound` | [88](../source/r0222/sources/full-project/Certificate.lean#L88) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6F.score_bound` | [106](../source/r0222/sources/full-project/Certificate.lean#L106) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6F.score_append` | [124](../source/r0222/sources/full-project/Certificate.lean#L124) | propext |
| `ALLIS.Q6F.rankLoop_append` | [130](../source/r0222/sources/full-project/Certificate.lean#L130) | propext |
| `ALLIS.Q6F.scoreAgainst_correspondence` | [136](../source/r0222/sources/full-project/Certificate.lean#L136) | propext |
| `ALLIS.Q6F.score_correspondence` | [142](../source/r0222/sources/full-project/Certificate.lean#L142) | propext |
| `ALLIS.Q6F.budget_nonneg` | [152](../source/r0222/sources/full-project/Certificate.lean#L152) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6F.prefix_error` | [155](../source/r0222/sources/full-project/Certificate.lean#L155) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6F.certified_prefix_correct` | [170](../source/r0222/sources/full-project/Certificate.lean#L170) | Classical.choice, Quot.sound, propext |

### `CostModel`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Q6B.dot_sum_left` | [24](../source/r0222/sources/full-project/CostModel.lean#L24) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6B.dot_sum_right` | [31](../source/r0222/sources/full-project/CostModel.lean#L31) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6B.rank_dot` | [38](../source/r0222/sources/full-project/CostModel.lean#L38) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6B.pure_dot4` | [46](../source/r0222/sources/full-project/CostModel.lean#L46) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6B.factorized_dot4` | [71](../source/r0222/sources/full-project/CostModel.lean#L71) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6B.loopCost_eq` | [84](../source/r0222/sources/full-project/CostModel.lean#L84) | propext |
| `ALLIS.Q6B.denseCost_formula` | [99](../source/r0222/sources/full-project/CostModel.lean#L99) | propext |
| `ALLIS.Q6B.factorCost_formula` | [102](../source/r0222/sources/full-project/CostModel.lean#L102) | propext |
| `ALLIS.Q6B.factorCost_monotone` | [106](../source/r0222/sources/full-project/CostModel.lean#L106) | propext |
| `ALLIS.Q6B.factorStorage_monotone` | [111](../source/r0222/sources/full-project/CostModel.lean#L111) | none |
| `ALLIS.Q6B.civic_dense_coordinates` | [115](../source/r0222/sources/full-project/CostModel.lean#L115) | propext |
| `ALLIS.Q6B.civic_rank_one_coordinates` | [117](../source/r0222/sources/full-project/CostModel.lean#L117) | none |
| `ALLIS.Q6B.civic_rank_one_arithmetic` | [119](../source/r0222/sources/full-project/CostModel.lean#L119) | propext |
| `ALLIS.Q6B.civic_rank_one_advantage` | [122](../source/r0222/sources/full-project/CostModel.lean#L122) | propext |
| `ALLIS.Q6B.civic_rank_3759_advantage` | [126](../source/r0222/sources/full-project/CostModel.lean#L126) | propext |
| `ALLIS.Q6B.civic_rank_3760_no_advantage` | [130](../source/r0222/sources/full-project/CostModel.lean#L130) | propext |
| `ALLIS.Q6B.civic_equal_rank_threshold` | [134](../source/r0222/sources/full-project/CostModel.lean#L134) | Quot.sound, propext |
| `ALLIS.Q6B.storage_saving_not_arithmetic_saving` | [148](../source/r0222/sources/full-project/CostModel.lean#L148) | propext |
| `ALLIS.Q6B.amortized_break_even` | [157](../source/r0222/sources/full-project/CostModel.lean#L157) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6B.setup_cannot_rescue_slower_query` | [166](../source/r0222/sources/full-project/CostModel.lean#L166) | Quot.sound, propext |

### `EndToEnd`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Q6D.missing_certificate_fallback` | [25](../source/r0222/sources/full-project/EndToEnd.lean#L25) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6D.negative_budget_fallback` | [29](../source/r0222/sources/full-project/EndToEnd.lean#L29) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6D.ambiguous_interval_fallback` | [33](../source/r0222/sources/full-project/EndToEnd.lean#L33) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6D.certified_accept` | [38](../source/r0222/sources/full-project/EndToEnd.lean#L38) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6D.certified_reject` | [43](../source/r0222/sources/full-project/EndToEnd.lean#L43) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6D.certified_true_sound` | [49](../source/r0222/sources/full-project/EndToEnd.lean#L49) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6D.certified_false_sound` | [60](../source/r0222/sources/full-project/EndToEnd.lean#L60) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6D.hybrid_threshold_correct` | [73](../source/r0222/sources/full-project/EndToEnd.lean#L73) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6D.release_requires_authority` | [93](../source/r0222/sources/full-project/EndToEnd.lean#L93) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6D.release_equivalence` | [97](../source/r0222/sources/full-project/EndToEnd.lean#L97) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6D.workload_break_even` | [114](../source/r0222/sources/full-project/EndToEnd.lean#L114) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6D.all_fallback_no_gain` | [124](../source/r0222/sources/full-project/EndToEnd.lean#L124) | Quot.sound, propext |
| `ALLIS.Q6D.slow_attempt_no_gain` | [129](../source/r0222/sources/full-project/EndToEnd.lean#L129) | Quot.sound, propext |
| `ALLIS.Q6D.dense_certificate_no_gain` | [135](../source/r0222/sources/full-project/EndToEnd.lean#L135) | Quot.sound, propext |
| `ALLIS.Q6D.fallback_cost_monotone` | [144](../source/r0222/sources/full-project/EndToEnd.lean#L144) | Quot.sound, propext |
| `ALLIS.Q6D.fallback_count_le_length` | [159](../source/r0222/sources/full-project/EndToEnd.lean#L159) | Quot.sound, propext |
| `ALLIS.Q6D.batch_break_even` | [165](../source/r0222/sources/full-project/EndToEnd.lean#L165) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6D.two_fallbacks_gain` | [172](../source/r0222/sources/full-project/EndToEnd.lean#L172) | propext |
| `ALLIS.Q6D.three_fallbacks_no_gain` | [177](../source/r0222/sources/full-project/EndToEnd.lean#L177) | propext |

### `EpistemicBoundary`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Q9F.collision_no_exact_decoder` | [29](../source/r0222/sources/full-project/EpistemicBoundary.lean#L29) | none |
| `ALLIS.Q9F.support_sound` | [41](../source/r0222/sources/full-project/EpistemicBoundary.lean#L41) | propext |
| `ALLIS.Q9F.refute_sound` | [47](../source/r0222/sources/full-project/EpistemicBoundary.lean#L47) | propext |
| `ALLIS.Q9F.ambiguity_not_support` | [53](../source/r0222/sources/full-project/EpistemicBoundary.lean#L53) | propext |
| `ALLIS.Q9F.empty_not_support` | [57](../source/r0222/sources/full-project/EpistemicBoundary.lean#L57) | propext |
| `ALLIS.Q9F.denial_withheld` | [61](../source/r0222/sources/full-project/EpistemicBoundary.lean#L61) | propext |
| `ALLIS.Q9F.support_requires_both` | [65](../source/r0222/sources/full-project/EpistemicBoundary.lean#L65) | propext |

### `Evolution`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Q7C.score_add` | [16](../source/r0222/sources/full-project/Evolution.lean#L16) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7C.initial_consistent` | [40](../source/r0222/sources/full-project/Evolution.lean#L40) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7C.enter_consistent` | [44](../source/r0222/sources/full-project/Evolution.lean#L44) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7C.consistent_exact` | [51](../source/r0222/sources/full-project/Evolution.lean#L51) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7C.advance_consistent` | [62](../source/r0222/sources/full-project/Evolution.lean#L62) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7C.step_success` | [77](../source/r0222/sources/full-project/Evolution.lean#L77) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7C.step_consistent` | [86](../source/r0222/sources/full-project/Evolution.lean#L86) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7C.step_retains_source` | [92](../source/r0222/sources/full-project/Evolution.lean#L92) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7C.stale_denied` | [99](../source/r0222/sources/full-project/Evolution.lean#L99) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7C.wrong_scope_denied` | [104](../source/r0222/sources/full-project/Evolution.lean#L104) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7C.revoked_denied` | [109](../source/r0222/sources/full-project/Evolution.lean#L109) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7C.unauthorized_delta_denied` | [114](../source/r0222/sources/full-project/Evolution.lean#L114) | Classical.choice, Quot.sound, propext |

### `Executable`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Q6E.dotLoop_value` | [23](../source/r0222/sources/full-project/Executable.lean#L23) | propext |
| `ALLIS.Q6E.dotLoop_cost` | [28](../source/r0222/sources/full-project/Executable.lean#L28) | propext |
| `ALLIS.Q6E.pairLoop_value` | [41](../source/r0222/sources/full-project/Executable.lean#L41) | propext |
| `ALLIS.Q6E.pairLoop_cost` | [47](../source/r0222/sources/full-project/Executable.lean#L47) | Quot.sound, propext |
| `ALLIS.Q6E.rankLoop_value` | [67](../source/r0222/sources/full-project/Executable.lean#L67) | propext |
| `ALLIS.Q6E.rankLoop_cost` | [73](../source/r0222/sources/full-project/Executable.lean#L73) | Quot.sound, propext |
| `ALLIS.Q6E.rank_cost_model` | [86](../source/r0222/sources/full-project/Executable.lean#L86) | Quot.sound, propext |
| `ALLIS.Q6E.dense_cost_model` | [92](../source/r0222/sources/full-project/Executable.lean#L92) | propext |
| `ALLIS.Q6E.malformed_shape_rejected` | [112](../source/r0222/sources/full-project/Executable.lean#L112) | propext |
| `ALLIS.Q6E.integer_choice_agrees` | [123](../source/r0222/sources/full-project/Executable.lean#L123) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6E.certified_no_fallback` | [137](../source/r0222/sources/full-project/Executable.lean#L137) | propext |
| `ALLIS.Q6E.missing_uses_fallback` | [142](../source/r0222/sources/full-project/Executable.lean#L142) | propext |
| `ALLIS.Q6E.execute_correct` | [146](../source/r0222/sources/full-project/Executable.lean#L146) | propext |
| `ALLIS.Q6E.unauthorized_no_reference` | [163](../source/r0222/sources/full-project/Executable.lean#L163) | none |
| `ALLIS.Q6E.governed_correct` | [166](../source/r0222/sources/full-project/Executable.lean#L166) | propext |

### `GaugeTransport`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Q7F.gauge_expand` | [16](../source/r0222/sources/full-project/GaugeTransport.lean#L16) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7F.left_gauge_inverse` | [21](../source/r0222/sources/full-project/GaugeTransport.lean#L21) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7F.right_gauge_inverse` | [26](../source/r0222/sources/full-project/GaugeTransport.lean#L26) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7F.gauge_score` | [31](../source/r0222/sources/full-project/GaugeTransport.lean#L31) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7F.gauge_mix_commute` | [36](../source/r0222/sources/full-project/GaugeTransport.lean#L36) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7F.gauge_reindex_commute` | [42](../source/r0222/sources/full-project/GaugeTransport.lean#L42) | Quot.sound, propext |
| `ALLIS.Q7F.expand_reindex` | [47](../source/r0222/sources/full-project/GaugeTransport.lean#L47) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7F.combined_score` | [52](../source/r0222/sources/full-project/GaugeTransport.lean#L52) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7F.gauge_success` | [72](../source/r0222/sources/full-project/GaugeTransport.lean#L72) | propext |
| `ALLIS.Q7F.gauge_preserves_relation` | [80](../source/r0222/sources/full-project/GaugeTransport.lean#L80) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7F.gauge_retains_source` | [87](../source/r0222/sources/full-project/GaugeTransport.lean#L87) | propext |
| `ALLIS.Q7F.stale_gauge_denied` | [94](../source/r0222/sources/full-project/GaugeTransport.lean#L94) | propext |
| `ALLIS.Q7F.revoked_gauge_denied` | [98](../source/r0222/sources/full-project/GaugeTransport.lean#L98) | propext |
| `ALLIS.Q7F.unauthorized_gauge_denied` | [102](../source/r0222/sources/full-project/GaugeTransport.lean#L102) | propext |

### `Geometry`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Q7D.response_invariant` | [15](../source/r0222/sources/full-project/Geometry.lean#L15) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7D.joint_invariant` | [21](../source/r0222/sources/full-project/Geometry.lean#L21) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7D.reindex_roundtrip` | [28](../source/r0222/sources/full-project/Geometry.lean#L28) | Quot.sound, propext |
| `ALLIS.Q7D.translation_invariant` | [38](../source/r0222/sources/full-project/Geometry.lean#L38) | Quot.sound, propext |
| `ALLIS.Q7D.swap_invariant` | [43](../source/r0222/sources/full-project/Geometry.lean#L43) | Quot.sound, propext |
| `ALLIS.Q7D.transport_success` | [83](../source/r0222/sources/full-project/Geometry.lean#L83) | Quot.sound, propext |
| `ALLIS.Q7D.view_exact` | [91](../source/r0222/sources/full-project/Geometry.lean#L91) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7D.view_retains_identity` | [100](../source/r0222/sources/full-project/Geometry.lean#L100) | Quot.sound, propext |
| `ALLIS.Q7D.stale_map_denied` | [107](../source/r0222/sources/full-project/Geometry.lean#L107) | Quot.sound, propext |
| `ALLIS.Q7D.wrong_source_denied` | [111](../source/r0222/sources/full-project/Geometry.lean#L111) | Quot.sound, propext |
| `ALLIS.Q7D.unverified_map_denied` | [115](../source/r0222/sources/full-project/Geometry.lean#L115) | Quot.sound, propext |
| `ALLIS.Q7D.target_denied` | [119](../source/r0222/sources/full-project/Geometry.lean#L119) | Quot.sound, propext |
| `ALLIS.Q7D.revoked_transport_denied` | [123](../source/r0222/sources/full-project/Geometry.lean#L123) | Quot.sound, propext |

### `Handoff`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Q7B.handoff_success` | [62](../source/r0222/sources/full-project/Handoff.lean#L62) | propext |
| `ALLIS.Q7B.binding_mismatch_denied` | [69](../source/r0222/sources/full-project/Handoff.lean#L69) | propext |
| `ALLIS.Q7B.false_geography_denied` | [73](../source/r0222/sources/full-project/Handoff.lean#L73) | propext |
| `ALLIS.Q7B.expired_denied` | [77](../source/r0222/sources/full-project/Handoff.lean#L77) | propext |
| `ALLIS.Q7B.revoked_denied` | [81](../source/r0222/sources/full-project/Handoff.lean#L81) | propext |
| `ALLIS.Q7B.private_geo_denied` | [85](../source/r0222/sources/full-project/Handoff.lean#L85) | propext |
| `ALLIS.Q7B.no_semantic_read_denied` | [89](../source/r0222/sources/full-project/Handoff.lean#L89) | propext |
| `ALLIS.Q7B.missing_relation_denied` | [93](../source/r0222/sources/full-project/Handoff.lean#L93) | propext |
| `ALLIS.Q7B.missing_payload_check_denied` | [97](../source/r0222/sources/full-project/Handoff.lean#L97) | propext |
| `ALLIS.Q7B.contracted_exact` | [111](../source/r0222/sources/full-project/Handoff.lean#L111) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7B.same_marginals_different_joint` | [121](../source/r0222/sources/full-project/Handoff.lean#L121) | Classical.choice, Quot.sound, propext |

### `JointEvolution`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Q7E.mix_expand` | [17](../source/r0222/sources/full-project/JointEvolution.lean#L17) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7E.mix_inverse` | [25](../source/r0222/sources/full-project/JointEvolution.lean#L25) | Quot.sound, propext |
| `ALLIS.Q7E.bond_response_exact` | [41](../source/r0222/sources/full-project/JointEvolution.lean#L41) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7E.bond_score_exact` | [51](../source/r0222/sources/full-project/JointEvolution.lean#L51) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7E.bond_score_reordered` | [59](../source/r0222/sources/full-project/JointEvolution.lean#L59) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7E.start_exact` | [80](../source/r0222/sources/full-project/JointEvolution.lean#L80) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7E.joint_success` | [96](../source/r0222/sources/full-project/JointEvolution.lean#L96) | propext |
| `ALLIS.Q7E.joint_transition_exact` | [105](../source/r0222/sources/full-project/JointEvolution.lean#L105) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q7E.joint_retains_source` | [112](../source/r0222/sources/full-project/JointEvolution.lean#L112) | propext |
| `ALLIS.Q7E.stale_joint_denied` | [119](../source/r0222/sources/full-project/JointEvolution.lean#L119) | propext |
| `ALLIS.Q7E.revoked_joint_denied` | [123](../source/r0222/sources/full-project/JointEvolution.lean#L123) | propext |
| `ALLIS.Q7E.unauthorized_joint_denied` | [127](../source/r0222/sources/full-project/JointEvolution.lean#L127) | propext |
| `ALLIS.Q7E.same_row_denied` | [131](../source/r0222/sources/full-project/JointEvolution.lean#L131) | propext |

### `Regression`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Q6.authority_positive` | [29](../source/r0222/sources/full-project/Regression.lean#L29) | none |
| `ALLIS.Q6.authority_expired` | [31](../source/r0222/sources/full-project/Regression.lean#L31) | none |
| `ALLIS.Q6.authority_consumed` | [33](../source/r0222/sources/full-project/Regression.lean#L33) | none |
| `ALLIS.Q6.authority_revoked` | [35](../source/r0222/sources/full-project/Regression.lean#L35) | none |
| `ALLIS.Q6.belief_positive` | [37](../source/r0222/sources/full-project/Regression.lean#L37) | none |
| `ALLIS.Q6.belief_wrong_revision` | [39](../source/r0222/sources/full-project/Regression.lean#L39) | none |
| `ALLIS.Q6.belief_wrong_predecessor` | [43](../source/r0222/sources/full-project/Regression.lean#L43) | none |
| `ALLIS.Q6.belief_substituted_evidence` | [47](../source/r0222/sources/full-project/Regression.lean#L47) | none |
| `ALLIS.Q6.belief_stale_config` | [50](../source/r0222/sources/full-project/Regression.lean#L50) | none |
| `ALLIS.Q6.belief_missing_authority` | [53](../source/r0222/sources/full-project/Regression.lean#L53) | none |
| `ALLIS.Q6.belief_missing_qualification` | [56](../source/r0222/sources/full-project/Regression.lean#L56) | none |
| `ALLIS.Q6.belief_missing_permission` | [59](../source/r0222/sources/full-project/Regression.lean#L59) | none |
| `ALLIS.Q6.belief_replay` | [62](../source/r0222/sources/full-project/Regression.lean#L62) | none |
| `ALLIS.Q6.read_positive` | [64](../source/r0222/sources/full-project/Regression.lean#L64) | none |
| `ALLIS.Q6.read_missing_authority` | [66](../source/r0222/sources/full-project/Regression.lean#L66) | none |
| `ALLIS.Q6.read_stale_config` | [68](../source/r0222/sources/full-project/Regression.lean#L68) | none |
| `ALLIS.Q6.retraction_retains_history` | [73](../source/r0222/sources/full-project/Regression.lean#L73) | none |
| `ALLIS.Q6.retraction_not_read` | [75](../source/r0222/sources/full-project/Regression.lean#L75) | none |
| `ALLIS.Q6.revoked_not_read` | [77](../source/r0222/sources/full-project/Regression.lean#L77) | propext |
| `ALLIS.Q6.restored_not_read` | [79](../source/r0222/sources/full-project/Regression.lean#L79) | propext |
| `ALLIS.Q6.restored_durable_revocation` | [81](../source/r0222/sources/full-project/Regression.lean#L81) | propext |
| `ALLIS.Q6.historical_terminal_totality_false` | [84](../source/r0222/sources/full-project/Regression.lean#L84) | none |
| `ALLIS.Q6.disabled_dgm_not_global_freeze` | [87](../source/r0222/sources/full-project/Regression.lean#L87) | propext |
| `ALLIS.Q6.dgm_missing_lean` | [92](../source/r0222/sources/full-project/Regression.lean#L92) | propext |
| `ALLIS.Q6.dgm_failed_connector` | [96](../source/r0222/sources/full-project/Regression.lean#L96) | propext |
| `ALLIS.Q6.identity_not_rank_one` | [103](../source/r0222/sources/full-project/Regression.lean#L103) | Classical.choice, Quot.sound, propext |

### `RelationalInterval`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Q9G.possible_true_iff_upper` | [9](../source/r0222/sources/full-project/RelationalInterval.lean#L9) | none |
| `ALLIS.Q9G.possible_false_iff_not_lower` | [21](../source/r0222/sources/full-project/RelationalInterval.lean#L21) | none |
| `ALLIS.Q9G.interval_cannot_reverse` | [33](../source/r0222/sources/full-project/RelationalInterval.lean#L33) | none |

### `SourceBudget`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Q9H.mismatch_budget_coverage` | [7](../source/r0222/sources/full-project/SourceBudget.lean#L7) | none |
| `ALLIS.Q9H.ambiguity_persists_with_budget` | [14](../source/r0222/sources/full-project/SourceBudget.lean#L14) | none |

### `TensorNetwork`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.Q6H.pure2_dot` | [13](../source/r0222/sources/full-project/TensorNetwork.lean#L13) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6H.transfer_exact` | [38](../source/r0222/sources/full-project/TensorNetwork.lean#L38) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6H.transfer_twice` | [47](../source/r0222/sources/full-project/TensorNetwork.lean#L47) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6H.transfer_reorder` | [57](../source/r0222/sources/full-project/TensorNetwork.lean#L57) | Classical.choice, Quot.sound, propext |
| `ALLIS.Q6H.storage_equal` | [85](../source/r0222/sources/full-project/TensorNetwork.lean#L85) | propext |
| `ALLIS.Q6H.storage_rank_one` | [89](../source/r0222/sources/full-project/TensorNetwork.lean#L89) | propext |
| `ALLIS.Q6H.work_equal` | [101](../source/r0222/sources/full-project/TensorNetwork.lean#L101) | propext |
| `ALLIS.Q6H.rank_one_work` | [105](../source/r0222/sources/full-project/TensorNetwork.lean#L105) | propext |
| `ALLIS.Q6H.civic_storage_8` | [109](../source/r0222/sources/full-project/TensorNetwork.lean#L109) | none |
| `ALLIS.Q6H.civic_work_8` | [111](../source/r0222/sources/full-project/TensorNetwork.lean#L111) | none |

## H_people

### `HPeople`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.HPeople.space_complete` | [33](../source/r0222-h-people/HPeople.lean#L33) | Classical.choice, Quot.sound, propext |
| `ALLIS.HPeople.inner_is_sum_over_people` | [37](../source/r0222-h-people/HPeople.lean#L37) | Classical.choice, Quot.sound, propext |
| `ALLIS.HPeople.norm_sq_is_sum_over_people` | [42](../source/r0222-h-people/HPeople.lean#L42) | Classical.choice, Quot.sound, propext |
| `ALLIS.HPeople.dimension` | [56](../source/r0222-h-people/HPeople.lean#L56) | Classical.choice, Quot.sound, propext |
| `ALLIS.HPeople.parts_determine_state` | [61](../source/r0222-h-people/HPeople.lean#L61) | Classical.choice, Quot.sound, propext |
| `ALLIS.HPeople.setPart_own` | [72](../source/r0222-h-people/HPeople.lean#L72) | Classical.choice, Quot.sound, propext |
| `ALLIS.HPeople.setPart_other` | [78](../source/r0222-h-people/HPeople.lean#L78) | Classical.choice, Quot.sound, propext |
| `ALLIS.HPeople.place_own` | [88](../source/r0222-h-people/HPeople.lean#L88) | Classical.choice, Quot.sound, propext |
| `ALLIS.HPeople.place_other` | [90](../source/r0222-h-people/HPeople.lean#L90) | Classical.choice, Quot.sound, propext |
| `ALLIS.HPeople.people_orthogonal` | [94](../source/r0222-h-people/HPeople.lean#L94) | Classical.choice, Quot.sound, propext |
| `ALLIS.HPeople.place_keeps_length` | [106](../source/r0222-h-people/HPeople.lean#L106) | Classical.choice, Quot.sound, propext |
| `ALLIS.HPeople.saving_changes_only_the_owner` | [130](../source/r0222-h-people/HPeople.lean#L130) | Classical.choice, Quot.sound, propext |
| `ALLIS.HPeople.forgetting_empties_the_part` | [134](../source/r0222-h-people/HPeople.lean#L134) | Classical.choice, Quot.sound, propext |
| `ALLIS.HPeople.forgetting_leaves_everyone_else` | [137](../source/r0222-h-people/HPeople.lean#L137) | Classical.choice, Quot.sound, propext |
| `ALLIS.HPeople.refused_when_not_allowed` | [161](../source/r0222-h-people/HPeople.lean#L161) | Classical.choice, Quot.sound, propext |
| `ALLIS.HPeople.nobody_else_can_read` | [168](../source/r0222-h-people/HPeople.lean#L168) | Classical.choice, Quot.sound, propext |
| `ALLIS.HPeople.no_read_without_retrieval_permission` | [172](../source/r0222-h-people/HPeople.lean#L172) | Classical.choice, Quot.sound, propext |
| `ALLIS.HPeople.no_read_without_disclosure_permission` | [176](../source/r0222-h-people/HPeople.lean#L176) | Classical.choice, Quot.sound, propext |
| `ALLIS.HPeople.no_read_after_permission_is_revoked` | [180](../source/r0222-h-people/HPeople.lean#L180) | Classical.choice, Quot.sound, propext |
| `ALLIS.HPeople.no_read_when_permission_is_used_up` | [184](../source/r0222-h-people/HPeople.lean#L184) | Classical.choice, Quot.sound, propext |
| `ALLIS.HPeople.allowed_read_is_answered` | [189](../source/r0222-h-people/HPeople.lean#L189) | Classical.choice, Quot.sound, propext |
| `ALLIS.HPeople.read_gives_only_your_own_part` | [196](../source/r0222-h-people/HPeople.lean#L196) | Classical.choice, Quot.sound, propext |
| `ALLIS.HPeople.one_time_permission_works_once` | [212](../source/r0222-h-people/HPeople.lean#L212) | Classical.choice, Quot.sound, propext |
| `ALLIS.HPeople.read_reveals_nothing_about_others` | [223](../source/r0222-h-people/HPeople.lean#L223) | Classical.choice, Quot.sound, propext |
| `ALLIS.HPeople.others_saving_does_not_change_your_read` | [229](../source/r0222-h-people/HPeople.lean#L229) | Classical.choice, Quot.sound, propext |
| `ALLIS.HPeople.others_forgetting_does_not_change_your_read` | [234](../source/r0222-h-people/HPeople.lean#L234) | Classical.choice, Quot.sound, propext |
| `ALLIS.HPeople.reading_is_not_model_packet_admission` | [239](../source/r0222-h-people/HPeople.lean#L239) | Classical.choice, Quot.sound, propext |

## Memory path

### `MemoryPath`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.MemoryPath.who_mem` | [240](../source/r0227-memory-path/MemoryPath.lean#L240) | Quot.sound, propext |
| `ALLIS.MemoryPath.allowed_on` | [243](../source/r0227-memory-path/MemoryPath.lean#L243) | Quot.sound, propext |
| `ALLIS.MemoryPath.usable_own` | [246](../source/r0227-memory-path/MemoryPath.lean#L246) | Quot.sound, propext |
| `ALLIS.MemoryPath.usable_sub` | [252](../source/r0227-memory-path/MemoryPath.lean#L252) | propext |
| `ALLIS.MemoryPath.fetch_mem` | [256](../source/r0227-memory-path/MemoryPath.lean#L256) | Quot.sound, propext |
| `ALLIS.MemoryPath.offer_mem` | [262](../source/r0227-memory-path/MemoryPath.lean#L262) | Quot.sound, propext |
| `ALLIS.MemoryPath.mem_change` | [268](../source/r0227-memory-path/MemoryPath.lean#L268) | Classical.choice, Quot.sound, propext |
| `ALLIS.MemoryPath.change_perms` | [277](../source/r0227-memory-path/MemoryPath.lean#L277) | Quot.sound, propext |
| `ALLIS.MemoryPath.same_offer` | [285](../source/r0227-memory-path/MemoryPath.lean#L285) | Quot.sound, propext |
| `ALLIS.MemoryPath.good_fresh` | [315](../source/r0227-memory-path/MemoryPath.lean#L315) | Quot.sound, propext |
| `ALLIS.MemoryPath.good_less` | [319](../source/r0227-memory-path/MemoryPath.lean#L319) | none |
| `ALLIS.MemoryPath.nodup_filter` | [334](../source/r0227-memory-path/MemoryPath.lean#L334) | propext |
| `ALLIS.MemoryPath.good_state` | [339](../source/r0227-memory-path/MemoryPath.lean#L339) | none |
| `ALLIS.MemoryPath.good_step` | [363](../source/r0227-memory-path/MemoryPath.lean#L363) | Classical.choice, Quot.sound, propext |
| `ALLIS.MemoryPath.good_path` | [609](../source/r0227-memory-path/MemoryPath.lean#L609) | Classical.choice, Quot.sound, propext |
| `ALLIS.MemoryPath.models_get_only_own_memories` | [617](../source/r0227-memory-path/MemoryPath.lean#L617) | Classical.choice, Quot.sound, propext |
| `ALLIS.MemoryPath.approval_needs_own_session` | [622](../source/r0227-memory-path/MemoryPath.lean#L622) | Quot.sound, propext |
| `ALLIS.MemoryPath.lane_is_own` | [640](../source/r0227-memory-path/MemoryPath.lean#L640) | Quot.sound, propext |
| `ALLIS.MemoryPath.models_get_only_signed_memories` | [649](../source/r0227-memory-path/MemoryPath.lean#L649) | Classical.choice, Quot.sound, propext |
| `ALLIS.MemoryPath.nodup_map_eq` | [658](../source/r0227-memory-path/MemoryPath.lean#L658) | Quot.sound, propext |
| `ALLIS.MemoryPath.one_use_each` | [670](../source/r0227-memory-path/MemoryPath.lean#L670) | Classical.choice, Quot.sound, propext |
| `ALLIS.MemoryPath.answer_leaves_only_if_still_allowed` | [684](../source/r0227-memory-path/MemoryPath.lean#L684) | Quot.sound, propext |
| `ALLIS.MemoryPath.delivered_was_handed` | [700](../source/r0227-memory-path/MemoryPath.lean#L700) | Classical.choice, Quot.sound, propext |
| `ALLIS.MemoryPath.turning_off_works` | [713](../source/r0227-memory-path/MemoryPath.lean#L713) | Classical.choice, Quot.sound, propext |
| `ALLIS.MemoryPath.off_step` | [734](../source/r0227-memory-path/MemoryPath.lean#L734) | Classical.choice, Quot.sound, propext |
| `ALLIS.MemoryPath.off_means_off` | [862](../source/r0227-memory-path/MemoryPath.lean#L862) | Classical.choice, Quot.sound, propext |
| `ALLIS.MemoryPath.prompt_on_its_way_can_land` | [874](../source/r0227-memory-path/MemoryPath.lean#L874) | Quot.sound, propext |
| `ALLIS.MemoryPath.mem_add` | [879](../source/r0227-memory-path/MemoryPath.lean#L879) | propext |
| `ALLIS.MemoryPath.typed_by_signed_in_person` | [887](../source/r0227-memory-path/MemoryPath.lean#L887) | Quot.sound, propext |
| `ALLIS.MemoryPath.saved_only_for_its_author` | [911](../source/r0227-memory-path/MemoryPath.lean#L911) | Quot.sound, propext |
| `ALLIS.MemoryPath.delete_works` | [976](../source/r0227-memory-path/MemoryPath.lean#L976) | Classical.choice, Quot.sound, propext |
| `ALLIS.MemoryPath.delete_all_works` | [983](../source/r0227-memory-path/MemoryPath.lean#L983) | Classical.choice, Quot.sound, propext |
| `ALLIS.MemoryPath.delete_leaves_others` | [991](../source/r0227-memory-path/MemoryPath.lean#L991) | Quot.sound, propext |
| `ALLIS.MemoryPath.gone_stays_gone` | [1001](../source/r0227-memory-path/MemoryPath.lean#L1001) | propext |
| `ALLIS.MemoryPath.deleted_is_not_used` | [1054](../source/r0227-memory-path/MemoryPath.lean#L1054) | Quot.sound, propext |

## Memory sync

### `MemorySync`

| Theorem | Line | Axioms used |
|---|---:|---|
| `ALLIS.MemorySync.fix_same` | [157](../source/r0232-memory-sync/MemorySync.lean#L157) | Quot.sound, propext |
| `ALLIS.MemorySync.fix_main` | [164](../source/r0232-memory-sync/MemorySync.lean#L164) | Quot.sound, propext |
| `ALLIS.MemorySync.fix_of_same` | [171](../source/r0232-memory-sync/MemorySync.lean#L171) | Quot.sound, propext |
| `ALLIS.MemorySync.truth_of_same` | [178](../source/r0232-memory-sync/MemorySync.lean#L178) | Quot.sound, propext |
| `ALLIS.MemorySync.main_none_of_truth` | [181](../source/r0232-memory-sync/MemorySync.lean#L181) | propext |
| `ALLIS.MemorySync.act_repair_truth` | [185](../source/r0232-memory-sync/MemorySync.lean#L185) | Quot.sound, propext |
| `ALLIS.MemorySync.act_damage_truth` | [195](../source/r0232-memory-sync/MemorySync.lean#L195) | propext |
| `ALLIS.MemorySync.act_save_truth` | [200](../source/r0232-memory-sync/MemorySync.lean#L200) | propext |
| `ALLIS.MemorySync.act_saveAlone_truth` | [205](../source/r0232-memory-sync/MemorySync.lean#L205) | propext |
| `ALLIS.MemorySync.act_delete_truth` | [209](../source/r0232-memory-sync/MemorySync.lean#L209) | propext |
| `ALLIS.MemorySync.act_clear_none` | [216](../source/r0232-memory-sync/MemorySync.lean#L216) | propext |
| `ALLIS.MemorySync.view_slot` | [224](../source/r0232-memory-sync/MemorySync.lean#L224) | propext |
| `ALLIS.MemorySync.view_slot_other` | [230](../source/r0232-memory-sync/MemorySync.lean#L230) | propext |
| `ALLIS.MemorySync.put_other` | [239](../source/r0232-memory-sync/MemorySync.lean#L239) | propext |
| `ALLIS.MemorySync.put_self` | [247](../source/r0232-memory-sync/MemorySync.lean#L247) | propext |
| `ALLIS.MemorySync.put_keeps_rows` | [253](../source/r0232-memory-sync/MemorySync.lean#L253) | propext |
| `ALLIS.MemorySync.put_tidy` | [260](../source/r0232-memory-sync/MemorySync.lean#L260) | propext |
| `ALLIS.MemorySync.each_tidy` | [289](../source/r0232-memory-sync/MemorySync.lean#L289) | propext |
| `ALLIS.MemorySync.each_other` | [297](../source/r0232-memory-sync/MemorySync.lean#L297) | propext |
| `ALLIS.MemorySync.each_mem` | [308](../source/r0232-memory-sync/MemorySync.lean#L308) | Quot.sound, propext |
| `ALLIS.MemorySync.toMain_twice` | [327](../source/r0232-memory-sync/MemorySync.lean#L327) | propext |
| `ALLIS.MemorySync.dropBad_twice` | [331](../source/r0232-memory-sync/MemorySync.lean#L331) | Quot.sound, propext |
| `ALLIS.MemorySync.toDup_twice` | [337](../source/r0232-memory-sync/MemorySync.lean#L337) | propext |
| `ALLIS.MemorySync.settle_twice` | [340](../source/r0232-memory-sync/MemorySync.lean#L340) | propext |
| `ALLIS.MemorySync.agree_mem` | [344](../source/r0232-memory-sync/MemorySync.lean#L344) | Quot.sound, propext |
| `ALLIS.MemorySync.agree_other` | [355](../source/r0232-memory-sync/MemorySync.lean#L355) | propext |
| `ALLIS.MemorySync.agree_tidy` | [360](../source/r0232-memory-sync/MemorySync.lean#L360) | propext |
| `ALLIS.MemorySync.copies_match` | [365](../source/r0232-memory-sync/MemorySync.lean#L365) | Quot.sound, propext |
| `ALLIS.MemorySync.repair_twice` | [372](../source/r0232-memory-sync/MemorySync.lean#L372) | Classical.choice, Quot.sound, propext |
| `ALLIS.MemorySync.others_untouched` | [382](../source/r0232-memory-sync/MemorySync.lean#L382) | propext |
| `ALLIS.MemorySync.each_keeps_rows` | [385](../source/r0232-memory-sync/MemorySync.lean#L385) | propext |
| `ALLIS.MemorySync.others_rows_untouched` | [391](../source/r0232-memory-sync/MemorySync.lean#L391) | propext |
| `ALLIS.MemorySync.step_tidy` | [398](../source/r0232-memory-sync/MemorySync.lean#L398) | Quot.sound, propext |
| `ALLIS.MemorySync.step_other` | [403](../source/r0232-memory-sync/MemorySync.lean#L403) | Quot.sound, propext |
| `ALLIS.MemorySync.step_self` | [409](../source/r0232-memory-sync/MemorySync.lean#L409) | Quot.sound, propext |
| `ALLIS.MemorySync.run_tidy` | [415](../source/r0232-memory-sync/MemorySync.lean#L415) | Quot.sound, propext |
| `ALLIS.MemorySync.step_truth` | [426](../source/r0232-memory-sync/MemorySync.lean#L426) | Quot.sound, propext |
| `ALLIS.MemorySync.kept_until_own_change` | [439](../source/r0232-memory-sync/MemorySync.lean#L439) | Quot.sound, propext |
| `ALLIS.MemorySync.delete_counts` | [453](../source/r0232-memory-sync/MemorySync.lean#L453) | Quot.sound, propext |
| `ALLIS.MemorySync.deleted_never_returns` | [458](../source/r0232-memory-sync/MemorySync.lean#L458) | Quot.sound, propext |
| `ALLIS.MemorySync.cut_off_then_repaired` | [483](../source/r0232-memory-sync/MemorySync.lean#L483) | Quot.sound, propext |
| `ALLIS.MemorySync.second_save_cut_off_can_lose_it` | [505](../source/r0232-memory-sync/MemorySync.lean#L505) | propext |
| `ALLIS.MemorySync.single_step_closes_it` | [510](../source/r0232-memory-sync/MemorySync.lean#L510) | propext |

[Principal results](README.md) · [Reproduction](../reproduction/README.md) · [Start here](../README.md)
