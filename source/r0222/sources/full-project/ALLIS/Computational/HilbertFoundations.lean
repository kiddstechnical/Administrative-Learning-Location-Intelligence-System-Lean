import H384
import HilbertJcpSeparationR3

/-! Prospective typed projection contract, not live admission or an assertion
that named domains are linear subspaces. Carrier is parametric; only explicitly
H384-valued observations use the common Euclidean geometry. All correspondence
and authority flags are externally supplied evidence, not inferred from vectors.
-/
namespace ALLIS.Computational.HilbertFoundations

noncomputable section

abbrev Carrier := ALLIS.H384Candidate.H384

theorem carrier_complete : CompleteSpace Carrier := by
  infer_instance

theorem normalization_idempotent (x : Carrier) :
    ALLIS.H384Candidate.normalize (ALLIS.H384Candidate.normalize x) =
      ALLIS.H384Candidate.normalize x := by
  by_cases hx : x = 0
  · subst x
    simp only [ALLIS.H384Candidate.normalize_zero]
  · exact ALLIS.H384Candidate.normalize_idempotent_nonzero x hx

theorem normalized_nonzero (x : Carrier) (h : ALLIS.H384Candidate.Normalized x) :
    x ≠ 0 := by
  intro hz
  subst x
  exact ALLIS.H384Candidate.zero_not_normalized h

-- The unit sphere is not a submodule; zero membership alone rules it out.
theorem normalized_set_not_submodule (V : Submodule ℝ Carrier)
    (h : ∀ x : Carrier, x ∈ V ↔ ALLIS.H384Candidate.Normalized x) : False := by
  exact ALLIS.H384Candidate.zero_not_normalized ((h 0).mp V.zero_mem)

inductive Domain where
  | hApp | hCivic | hCommons | hGeo | hP | hPeople | hState | hT | hTime
  deriving DecidableEq, Repr

inductive Privacy where
  | publicData | privateData | secretData | mixed | notApplicable | unresolved
  deriving DecidableEq, Repr

structure ProducerContract where
  component : String
  model : String
  revision : String
  preprocessing : String
  normalization : String
  metric : String
  deriving DecidableEq, Repr

-- Domain is an index, not a claim of linear closure or a projection operator.
structure Observation (d : Domain) (A : Type) where
  value : A
  producer : ProducerContract
  sourceRef : String
  collection : String
  consumer : String
  privacy : Privacy

structure Qualification where
  semanticValidated : Bool
  provenanceValidated : Bool
  carrierMatched : Bool
  accuracyQualified : Bool
  modelToSource : Bool
  sourceToRuntime : Bool
  deriving DecidableEq, Repr

def qualified (q : Qualification) : Bool :=
  q.semanticValidated && q.provenanceValidated && q.carrierMatched &&
    q.accuracyQualified && q.modelToSource && q.sourceToRuntime

-- Each operation needs its own verified, exact-scope authority.
structure Permissions where
  persist : Bool
  retrieve : Bool
  contextualUse : Bool
  disclose : Bool
  jcpAdmission : Bool
  publish : Bool
  deriving DecidableEq, Repr

def persistReady (q : Qualification) (p : Permissions) : Bool :=
  qualified q && p.persist

def contextReady (q : Qualification) (p : Permissions) : Bool :=
  qualified q && p.contextualUse

def jcpReady (q : Qualification) (p : Permissions)
    (fieldInstalled commonProjectionVerified : Bool) : Bool :=
  qualified q && p.jcpAdmission && p.contextualUse && fieldInstalled && commonProjectionVerified

structure PairEvidence where
  semanticCompatible : Bool
  exactPairAuthority : Bool
  deriving DecidableEq, Repr

-- This conservative comparison only applies to two H384 observations of the
-- same typed domain, with equal contracts and separate pair-level evidence.
def comparisonGate {d : Domain} (x y : Observation d Carrier)
    (qx qy : Qualification) (e : PairEvidence) : Bool :=
  decide (x.producer = y.producer) && qualified qx && qualified qy &&
    e.semanticCompatible && e.exactPairAuthority

def compareDistance {d : Domain} (x y : Observation d Carrier)
    (qx qy : Qualification) (e : PairEvidence) : Option ℝ :=
  if comparisonGate x y qx qy e then some (dist x.value y.value) else none

theorem comparison_contract_required {d : Domain} (x y : Observation d Carrier)
    (qx qy : Qualification) (e : PairEvidence)
    (h : comparisonGate x y qx qy e = true) : x.producer = y.producer := by
  simp [comparisonGate, Bool.and_eq_true] at h
  tauto

theorem comparison_mismatch_denied {d : Domain} (x y : Observation d Carrier)
    (qx qy : Qualification) (e : PairEvidence)
    (h : x.producer ≠ y.producer) : compareDistance x y qx qy e = none := by
  simp [compareDistance, comparisonGate, h]

theorem comparison_semantics_denied {d : Domain} (x y : Observation d Carrier)
    (qx qy : Qualification) (e : PairEvidence)
    (h : e.semanticCompatible = false) : compareDistance x y qx qy e = none := by
  simp [compareDistance, comparisonGate, h]

theorem comparison_authority_denied {d : Domain} (x y : Observation d Carrier)
    (qx qy : Qualification) (e : PairEvidence)
    (h : e.exactPairAuthority = false) : compareDistance x y qx qy e = none := by
  simp [compareDistance, comparisonGate, h]

theorem comparison_result {d : Domain} (x y : Observation d Carrier)
    (qx qy : Qualification) (e : PairEvidence) (r : ℝ)
    (h : compareDistance x y qx qy e = some r) :
    comparisonGate x y qx qy e = true ∧ r = ‖x.value - y.value‖ := by
  by_cases hg : comparisonGate x y qx qy e = true
  · have heq : dist x.value y.value = r := by
      simpa [compareDistance, hg] using h
    exact ⟨hg, heq.symm.trans (ALLIS.H384Candidate.distance_is_norm_difference x.value y.value)⟩
  · simp [compareDistance, hg] at h

theorem missing_source_correspondence (q : Qualification)
    (h : q.modelToSource = false) : qualified q = false := by
  simp [qualified, h]

theorem missing_runtime_correspondence (q : Qualification)
    (h : q.sourceToRuntime = false) : qualified q = false := by
  simp [qualified, h]

theorem persistence_authority_required (q : Qualification) (p : Permissions)
    (h : p.persist = false) : persistReady q p = false := by
  simp [persistReady, h]

theorem contextual_authority_required (q : Qualification) (p : Permissions)
    (h : p.contextualUse = false) : contextReady q p = false := by
  simp [contextReady, h]

theorem jcp_authority_required (q : Qualification) (p : Permissions) (f v : Bool)
    (h : p.jcpAdmission = false) : jcpReady q p f v = false := by
  simp [jcpReady, h]

theorem jcp_field_required (q : Qualification) (p : Permissions) (v : Bool) :
    jcpReady q p false v = false := by
  simp [jcpReady]

theorem jcp_projection_required (q : Qualification) (p : Permissions) (f : Bool) :
    jcpReady q p f false = false := by
  simp [jcpReady]

-- Preserve the historical R3 snapshot; none means not addressed by this
-- historical model, not a new assertion of live permission or denial.
def historicalJcp (d : Domain) : Option Bool :=
  match d with
  | .hGeo => some (ALLIS.HilbertJcpSeparation.liveJcpAdmission
      ALLIS.HilbertJcpSeparation.currentJcpEvidence .hGeo)
  | .hP => some (ALLIS.HilbertJcpSeparation.liveJcpAdmission
      ALLIS.HilbertJcpSeparation.currentJcpEvidence .hP)
  | .hPeople => some (ALLIS.HilbertJcpSeparation.liveJcpAdmission
      ALLIS.HilbertJcpSeparation.currentJcpEvidence .hPeople)
  | _ => none

theorem historical_geo_nonadmitted : historicalJcp .hGeo = some false := by
  exact congrArg some ALLIS.HilbertJcpSeparation.current_hgeo_not_admitted_to_jcp

theorem historical_p_nonadmitted : historicalJcp .hP = some false := by
  exact congrArg some ALLIS.HilbertJcpSeparation.current_hp_not_admitted_to_jcp

theorem historical_people_nonadmitted : historicalJcp .hPeople = some false := by
  exact congrArg some ALLIS.HilbertJcpSeparation.current_hpeople_not_admitted_to_jcp

theorem temporal_labels_distinct : Domain.hT ≠ Domain.hTime := by decide

theorem civic_private_labels_distinct : Domain.hP ≠ Domain.hPeople := by decide

-- Synthetic counterexample: same exact carrier and vector, different producer
-- contracts. Equal coordinates cannot force comparison permission.
def fixtureProducer (model : String) : ProducerContract :=
  ⟨"synthetic", model, "1", "fixture", "none", "L2"⟩

def fixtureObservation (model : String) : Observation .hGeo Carrier :=
  ⟨0, fixtureProducer model, "fixture-source", "fixture-collection", "fixture", .publicData⟩

def fixtureQualified : Qualification := ⟨true, true, true, true, true, true⟩

def fixtureNoPermission : Permissions := ⟨false, false, false, false, false, false⟩

theorem fixture_equal_vectors_incompatible_contracts :
    (fixtureObservation "A").value = (fixtureObservation "B").value ∧
    comparisonGate (fixtureObservation "A") (fixtureObservation "B")
      fixtureQualified fixtureQualified ⟨true, true⟩ = false := by
  constructor
  · rfl
  · decide

theorem fixture_qualification_not_authority :
    qualified fixtureQualified = true ∧
    persistReady fixtureQualified fixtureNoPermission = false ∧
    contextReady fixtureQualified fixtureNoPermission = false ∧
    jcpReady fixtureQualified fixtureNoPermission true true = false := by
  decide

end
end ALLIS.Computational.HilbertFoundations
