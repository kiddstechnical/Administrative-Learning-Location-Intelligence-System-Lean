import ALLIS.Computational.HilbertFoundations

/-! Algebraic tensor research, separate from live runtime or Hilbert completion.
No named domain is assigned a carrier by this module. -/
namespace ALLIS.Computational.TensorComposition

open HilbertFoundations
noncomputable section

abbrev AlgebraicPair (A B : Type) [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] := TensorProduct ℝ A B

abbrev CivicTensor (A B T P : Type) [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup T] [Module ℝ T]
    [AddCommGroup P] [Module ℝ P] :=
  TensorProduct ℝ (TensorProduct ℝ (TensorProduct ℝ A B) T) P

def civicPure {A B T P : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup T] [Module ℝ T]
    [AddCommGroup P] [Module ℝ P] (a : A) (b : B) (t : T) (p : P) :
    CivicTensor A B T P :=
  TensorProduct.tmul ℝ (TensorProduct.tmul ℝ (TensorProduct.tmul ℝ a b) t) p

theorem pair_add_left (x z y : Carrier) :
    TensorProduct.tmul ℝ (x + z) y =
      TensorProduct.tmul ℝ x y + TensorProduct.tmul ℝ z y := by
  rw [TensorProduct.add_tmul]

theorem pair_add_right (x y z : Carrier) :
    TensorProduct.tmul ℝ x (y + z) =
      TensorProduct.tmul ℝ x y + TensorProduct.tmul ℝ x z := by
  rw [TensorProduct.tmul_add]

theorem pair_zero_left (y : Carrier) :
    TensorProduct.tmul ℝ (0 : Carrier) y = 0 := by simp

theorem pair_zero_right (x : Carrier) :
    TensorProduct.tmul ℝ x (0 : Carrier) = 0 := by simp

theorem pair_dimension : Module.finrank ℝ (AlgebraicPair Carrier Carrier) = 147456 := by
  norm_num [AlgebraicPair, Module.finrank_tensorProduct, ALLIS.H384Candidate.finrank_eq_384]

theorem civic_dimension_hypothetical :
    Module.finrank ℝ (CivicTensor Carrier Carrier Carrier Carrier) = 21743271936 := by
  norm_num [CivicTensor, Module.finrank_tensorProduct, ALLIS.H384Candidate.finrank_eq_384]

theorem cartesian_dimension : Module.finrank ℝ (Carrier × Carrier) = 768 := by
  norm_num [Module.finrank_prod, ALLIS.H384Candidate.finrank_eq_384]

theorem tensor_not_cartesian_dimension :
    Module.finrank ℝ (AlgebraicPair Carrier Carrier) ≠ Module.finrank ℝ (Carrier × Carrier) := by
  rw [pair_dimension, cartesian_dimension]
  decide

theorem tensor_not_h384_dimension :
    Module.finrank ℝ (AlgebraicPair Carrier Carrier) ≠ Module.finrank ℝ Carrier := by
  rw [pair_dimension, ALLIS.H384Candidate.finrank_eq_384]
  decide

-- Coordinate outer products of exact real vectors, not floating-point runtime.
def outer (x y : Fin 384 → ℝ) (i j : Fin 384) : ℝ := x i * y j

theorem outer_add_left (x z y : Fin 384 → ℝ) (i j : Fin 384) :
    outer (fun k => x k + z k) y i j = outer x y i j + outer z y i j := by
  simp [outer, add_mul]

theorem outer_add_right (x y z : Fin 384 → ℝ) (i j : Fin 384) :
    outer x (fun k => y k + z k) i j = outer x y i j + outer x z i j := by
  simp [outer, mul_add]

theorem outer_scale_left (a : ℝ) (x y : Fin 384 → ℝ) (i j : Fin 384) :
    outer (fun k => a * x k) y i j = a * outer x y i j := by
  simp [outer, mul_assoc]

theorem outer_scale_right (a : ℝ) (x y : Fin 384 → ℝ) (i j : Fin 384) :
    outer x (fun k => a * y k) i j = a * outer x y i j := by
  simp only [outer]
  ring

-- Product of coordinate inner sums equals the coordinate inner sum of two
-- outer products. No claim of a completed Hilbert tensor or runtime map.
theorem outer_inner_factorization (x y z w : Fin 384 → ℝ) :
    (∑ i : Fin 384, ∑ j : Fin 384, outer x y i j * outer z w i j) =
    (∑ i : Fin 384, x i * z i) * (∑ j : Fin 384, y j * w j) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [outer]
  ring

-- Independent, externally verified conditions for the historical four-factor
-- expression. Context readiness is the R8 gate; it is not disclosure authority.
structure CivicEvidence where
  appQ : Qualification
  geoQ : Qualification
  timeQ : Qualification
  peopleQ : Qualification
  appP : Permissions
  geoP : Permissions
  timeP : Permissions
  peopleP : Permissions
  exactCompositionAuthority : Bool
  protectedFactorAuthorized : Bool
  semanticCompositionVerified : Bool
  tensorRuntimeCorrespondence : Bool

def civicGate (e : CivicEvidence) : Bool :=
  contextReady e.appQ e.appP && contextReady e.geoQ e.geoP &&
  contextReady e.timeQ e.timeP && contextReady e.peopleQ e.peopleP &&
  e.exactCompositionAuthority && e.protectedFactorAuthorized &&
  e.semanticCompositionVerified && e.tensorRuntimeCorrespondence

def composeCivic {A B T P : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup T] [Module ℝ T]
    [AddCommGroup P] [Module ℝ P]
    (a : Observation .hApp A) (b : Observation .hGeo B)
    (t : Observation .hT T) (p : Observation .hPeople P) (e : CivicEvidence) :
    Option (CivicTensor A B T P) :=
  if civicGate e then some (civicPure a.value b.value t.value p.value) else none

theorem civic_missing_authority (e : CivicEvidence)
    (h : e.exactCompositionAuthority = false) : civicGate e = false := by
  simp [civicGate, h]

theorem civic_protected_factor_denied (e : CivicEvidence)
    (h : e.protectedFactorAuthorized = false) : civicGate e = false := by
  simp [civicGate, h]

theorem civic_people_context_denied (e : CivicEvidence)
    (h : e.peopleP.contextualUse = false) : civicGate e = false := by
  simp [civicGate, contextReady, h]

theorem civic_runtime_correspondence_required (e : CivicEvidence)
    (h : e.tensorRuntimeCorrespondence = false) : civicGate e = false := by
  simp [civicGate, h]

theorem civic_success_requires_gate
    (a : Observation .hApp Carrier) (b : Observation .hGeo Carrier)
    (t : Observation .hT Carrier) (p : Observation .hPeople Carrier)
    (e : CivicEvidence) (v : CivicTensor Carrier Carrier Carrier Carrier)
    (h : composeCivic a b t p e = some v) : civicGate e = true := by
  by_cases hg : civicGate e = true
  · exact hg
  · simp [composeCivic, hg] at h

-- A mathematical product does not create a new JCP field or grant.
theorem composition_not_jcp_authority (q : Qualification) (p : Permissions)
    (e : CivicEvidence) (_h : civicGate e = true) (v : Bool)
    (hp : p.jcpAdmission = false) : jcpReady q p true v = false := by
  exact jcp_authority_required q p true v hp

theorem composition_not_jcp_field (q : Qualification) (p : Permissions)
    (e : CivicEvidence) (_h : civicGate e = true) (v : Bool) :
    jcpReady q p false v = false := by
  exact jcp_field_required q p v

end
end ALLIS.Computational.TensorComposition
