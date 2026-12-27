import Std

namespace ALLIS
namespace HilbertJcpSeparation

/-!
R3 — axiom-free computational formalization of:

1. qualified static SpatialSandbox -> H_geo / TensorGeo value plane,
2. current judge_context_v2 Hilbert non-admission,
3. prospective authority-gated H_geo -> JCP transition.

Bool-valued implementation predicates are intentional.  They correspond to
observed/qualified implementation state and avoid importing propositional
extensionality into closed implementation-state proofs.
-/

inductive HilbertDomain where
  | hGeo
  | hP
  | hPeople
deriving DecidableEq, Repr


structure SpatialSandboxEvidence where
  sourceQualified : Bool
  staged : Bool
  evaluated : Bool
  promoted : Bool
  tensorGeoCorrespondence : Bool
  hAppHGeoAdmissionCorrespondence : Bool
deriving DecidableEq, Repr


def qualifiedSpatialSandboxEvidence : SpatialSandboxEvidence :=
  {
    sourceQualified := true
    staged := true
    evaluated := true
    promoted := true
    tensorGeoCorrespondence := true
    hAppHGeoAdmissionCorrespondence := true
  }


def spatialToHGeoStaticValuePlaneReady
    (e : SpatialSandboxEvidence) : Bool :=
  e.sourceQualified &&
  e.staged &&
  e.evaluated &&
  e.promoted &&
  e.tensorGeoCorrespondence


def hAppHGeoStaticAdmissionCorrespondence
    (e : SpatialSandboxEvidence) : Bool :=
  spatialToHGeoStaticValuePlaneReady e &&
  e.hAppHGeoAdmissionCorrespondence


theorem spatial_sandbox_to_hgeo_static_value_plane :
    spatialToHGeoStaticValuePlaneReady
      qualifiedSpatialSandboxEvidence = true := by
  rfl


theorem happ_x_hgeo_static_admission_correspondence :
    hAppHGeoStaticAdmissionCorrespondence
      qualifiedSpatialSandboxEvidence = true := by
  rfl


def currentJcpTopLevelFields : List String :=
  [
    "schema_version",
    "request_context",
    "approved_evidence",
    "wv_deliberative_context"
  ]


theorem current_jcp_has_exactly_four_top_level_fields :
    currentJcpTopLevelFields.length = 4 := by
  rfl


structure CurrentJcpEvidence where
  hGeoFieldPresent : Bool
  hPFieldPresent : Bool
  hPeopleFieldPresent : Bool
  hCommonsFieldPresent : Bool
  tensorGeoFieldPresent : Bool
  spatialFieldPresent : Bool
  authorityChainInstalled : Bool
  qualificationRootCorrespondence : Bool
  applicationAuthorityOwnerCorrespondence : Bool
deriving DecidableEq, Repr


def currentJcpEvidence : CurrentJcpEvidence :=
  {
    hGeoFieldPresent := false
    hPFieldPresent := false
    hPeopleFieldPresent := false
    hCommonsFieldPresent := false
    tensorGeoFieldPresent := false
    spatialFieldPresent := false
    authorityChainInstalled := false
    qualificationRootCorrespondence := false
    applicationAuthorityOwnerCorrespondence := false
  }


def currentJcpHilbertTensorSpatialFieldPresent
    (e : CurrentJcpEvidence) : Bool :=
  e.hGeoFieldPresent ||
  e.hPFieldPresent ||
  e.hPeopleFieldPresent ||
  e.hCommonsFieldPresent ||
  e.tensorGeoFieldPresent ||
  e.spatialFieldPresent


theorem current_jcp_has_no_hilbert_tensor_or_spatial_field_names :
    currentJcpHilbertTensorSpatialFieldPresent
      currentJcpEvidence = false := by
  rfl


def domainFieldPresent
    (e : CurrentJcpEvidence)
    (d : HilbertDomain) : Bool :=
  match d with
  | .hGeo => e.hGeoFieldPresent
  | .hP => e.hPFieldPresent
  | .hPeople => e.hPeopleFieldPresent


def authorizedJcpTransitionReady
    (e : CurrentJcpEvidence) : Bool :=
  e.authorityChainInstalled &&
  e.qualificationRootCorrespondence &&
  e.applicationAuthorityOwnerCorrespondence


def liveJcpAdmission
    (e : CurrentJcpEvidence)
    (d : HilbertDomain) : Bool :=
  domainFieldPresent e d &&
  authorizedJcpTransitionReady e


theorem current_jcp_no_hilbert_admission
    (d : HilbertDomain) :
    liveJcpAdmission currentJcpEvidence d = false := by
  cases d <;> rfl


theorem current_hgeo_not_admitted_to_jcp :
    liveJcpAdmission
      currentJcpEvidence
      HilbertDomain.hGeo = false := by
  rfl


theorem current_hp_not_admitted_to_jcp :
    liveJcpAdmission
      currentJcpEvidence
      HilbertDomain.hP = false := by
  rfl


theorem current_hpeople_not_admitted_to_jcp :
    liveJcpAdmission
      currentJcpEvidence
      HilbertDomain.hPeople = false := by
  rfl


theorem hp_is_not_hgeo :
    HilbertDomain.hP ≠ HilbertDomain.hGeo := by
  decide


theorem hpeople_is_not_hgeo :
    HilbertDomain.hPeople ≠ HilbertDomain.hGeo := by
  decide


structure ProspectiveHGeoTransitionEvidence where
  staticValuePlaneQualified : Bool
  jcpFieldInstalled : Bool
  authorityChainInstalled : Bool
  qualificationRootCorrespondence : Bool
  applicationAuthorityOwnerCorrespondence : Bool
deriving DecidableEq, Repr


def r10ProspectiveHGeoState :
    ProspectiveHGeoTransitionEvidence :=
  {
    staticValuePlaneQualified := true
    jcpFieldInstalled := false
    authorityChainInstalled := false
    qualificationRootCorrespondence := false
    applicationAuthorityOwnerCorrespondence := false
  }


def prospectiveHGeoLiveAdmissionReady
    (e : ProspectiveHGeoTransitionEvidence) : Bool :=
  e.staticValuePlaneQualified &&
  e.jcpFieldInstalled &&
  e.authorityChainInstalled &&
  e.qualificationRootCorrespondence &&
  e.applicationAuthorityOwnerCorrespondence


theorem r10_static_hgeo_candidate_is_not_live_jcp_admission :
    prospectiveHGeoLiveAdmissionReady
      r10ProspectiveHGeoState = false := by
  rfl


theorem static_hgeo_qualification_does_not_self_authorize :
    r10ProspectiveHGeoState.staticValuePlaneQualified = true ∧
    prospectiveHGeoLiveAdmissionReady
      r10ProspectiveHGeoState = false := by
  constructor
  · rfl
  · rfl


theorem absent_current_field_blocks_live_admission
    (e : CurrentJcpEvidence)
    (d : HilbertDomain)
    (hAbsent : domainFieldPresent e d = false) :
    liveJcpAdmission e d = false := by
  unfold liveJcpAdmission
  rw [hAbsent]
  rfl


theorem source_history_or_static_candidate_cannot_override_current_nonadmission
    (_sourcePresence : Bool)
    (_historicalCooccurrence : Bool)
    (_staticCandidateQualified : Bool)
    (d : HilbertDomain) :
    liveJcpAdmission currentJcpEvidence d = false := by
  cases d <;> rfl


end HilbertJcpSeparation
end ALLIS


#print axioms ALLIS.HilbertJcpSeparation.spatial_sandbox_to_hgeo_static_value_plane
#print axioms ALLIS.HilbertJcpSeparation.happ_x_hgeo_static_admission_correspondence
#print axioms ALLIS.HilbertJcpSeparation.current_jcp_has_exactly_four_top_level_fields
#print axioms ALLIS.HilbertJcpSeparation.current_jcp_has_no_hilbert_tensor_or_spatial_field_names
#print axioms ALLIS.HilbertJcpSeparation.current_jcp_no_hilbert_admission
#print axioms ALLIS.HilbertJcpSeparation.current_hgeo_not_admitted_to_jcp
#print axioms ALLIS.HilbertJcpSeparation.current_hp_not_admitted_to_jcp
#print axioms ALLIS.HilbertJcpSeparation.current_hpeople_not_admitted_to_jcp
#print axioms ALLIS.HilbertJcpSeparation.hp_is_not_hgeo
#print axioms ALLIS.HilbertJcpSeparation.hpeople_is_not_hgeo
#print axioms ALLIS.HilbertJcpSeparation.r10_static_hgeo_candidate_is_not_live_jcp_admission
#print axioms ALLIS.HilbertJcpSeparation.static_hgeo_qualification_does_not_self_authorize
#print axioms ALLIS.HilbertJcpSeparation.absent_current_field_blocks_live_admission
#print axioms ALLIS.HilbertJcpSeparation.source_history_or_static_candidate_cannot_override_current_nonadmission
