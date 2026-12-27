import ALLIS.Computational.HilbertFoundations

/-! Q7B: bounded public-only semantic/geographic candidate handoff.
The externally supplied evidence flags are not proof of real authority or
cryptographic verification. The pure handoff is not an IO security proof.
No production admission, persistence, disclosure or JCP extension. -/
namespace ALLIS.Q7B
open ALLIS.Computational.HilbertFoundations
open scoped BigOperators

structure Binding where
  subject : String
  requestId : String
  config : String
  purpose : String
  recipient : String
  entity : String
  semanticRef : String
  geographicRef : String
  semanticProducer : ProducerContract
  geographicProducer : ProducerContract
  payloadRef : String
  deriving DecidableEq, Repr

structure Request where
  binding : Binding
  now : Nat

structure Evidence where
  binding : Binding
  semanticEntity : String
  geographicEntity : String
  semanticQ : Qualification
  geographicQ : Qualification
  semanticP : Permissions
  geographicP : Permissions
  semanticPrivacy : Privacy
  geographicPrivacy : Privacy
  validFrom : Nat
  validUntil : Nat
  exactAuthority : Bool
  relationVerified : Bool
  notRevoked : Bool
  payloadVerified : Bool

def gate (r : Request) (e : Evidence) : Bool :=
  decide (r.binding = e.binding) &&
  decide (e.semanticEntity = r.binding.entity) &&
  decide (e.geographicEntity = r.binding.entity) &&
  contextReady e.semanticQ e.semanticP && e.semanticP.retrieve &&
  contextReady e.geographicQ e.geographicP && e.geographicP.retrieve &&
  decide (e.semanticPrivacy = .publicData) &&
  decide (e.geographicPrivacy = .publicData) &&
  decide (e.validFrom ≤ r.now) && decide (r.now < e.validUntil) &&
  e.exactAuthority && e.relationVerified && e.notRevoked && e.payloadVerified

-- Denotational authorization wrapper; an executable IO adapter must check
-- metadata before loading and verify the actual bytes before scoring.
def handoff {α : Type} (r : Request) (e : Evidence) (payload : Unit → α) : Option α :=
  if gate r e then some (payload ()) else none

theorem handoff_success {α : Type} (r : Request) (e : Evidence)
    (p : Unit → α) (v : α) (h : handoff r e p = some v) :
    gate r e = true ∧ p () = v := by
  by_cases hg : gate r e = true
  · exact ⟨hg, by simpa [handoff, hg] using h⟩
  · simp [handoff, hg] at h

theorem binding_mismatch_denied {α : Type} (r : Request) (e : Evidence)
    (p : Unit → α) (h : r.binding ≠ e.binding) : handoff r e p = none := by
  simp [handoff, gate, h]

theorem false_geography_denied {α : Type} (r : Request) (e : Evidence)
    (p : Unit → α) (h : e.geographicEntity ≠ r.binding.entity) : handoff r e p = none := by
  simp [handoff, gate, h]

theorem expired_denied {α : Type} (r : Request) (e : Evidence)
    (p : Unit → α) (h : ¬ r.now < e.validUntil) : handoff r e p = none := by
  simp [handoff, gate, h]

theorem revoked_denied {α : Type} (r : Request) (e : Evidence)
    (p : Unit → α) (h : e.notRevoked = false) : handoff r e p = none := by
  simp [handoff, gate, h]

theorem private_geo_denied {α : Type} (r : Request) (e : Evidence)
    (p : Unit → α) (h : e.geographicPrivacy ≠ .publicData) : handoff r e p = none := by
  simp [handoff, gate, h]

theorem no_semantic_read_denied {α : Type} (r : Request) (e : Evidence)
    (p : Unit → α) (h : e.semanticP.retrieve = false) : handoff r e p = none := by
  simp [handoff, gate, h]

theorem missing_relation_denied {α : Type} (r : Request) (e : Evidence)
    (p : Unit → α) (h : e.relationVerified = false) : handoff r e p = none := by
  simp [handoff, gate, h]

theorem missing_payload_check_denied {α : Type} (r : Request) (e : Evidence)
    (p : Unit → α) (h : e.payloadVerified = false) : handoff r e p = none := by
  simp [handoff, gate, h]

-- w is an explicitly witnessed joint relation, not an inferred outer product.
-- Scores are integer-valued synthetic features; no actual H384 embedding claim.
def jointScore {ι κ : Type} [Fintype ι] [Fintype κ]
    (s : ι → ℤ) (g : κ → ℤ) (w : ι → κ → ℤ) : ℤ :=
  ∑ i, ∑ j, s i * w i j * g j

def contractedScore {ι κ : Type} [Fintype ι] [Fintype κ]
    (s : ι → ℤ) (g : κ → ℤ) (w : ι → κ → ℤ) : ℤ :=
  ∑ i, s i * (∑ j, w i j * g j)

theorem contracted_exact {ι κ : Type} [Fintype ι] [Fintype κ]
    (s : ι → ℤ) (g : κ → ℤ) (w : ι → κ → ℤ) :
    jointScore s g w = contractedScore s g w := by
  simp only [jointScore, contractedScore, Finset.mul_sum, mul_assoc]

-- Small same-marginal relation: diagonal and anti-diagonal.
def diagonal (i j : Fin 2) : ℤ := if i = j then 1 else 0
def crossed (i j : Fin 2) : ℤ := if i = j then 0 else 1
def selected (i : Fin 2) : ℤ := if i = 0 then 1 else 0

theorem same_marginals_different_joint :
    (∀ i : Fin 2, (∑ j, diagonal i j) = ∑ j, crossed i j) ∧
    (∀ j : Fin 2, (∑ i, diagonal i j) = ∑ i, crossed i j) ∧
    jointScore selected selected diagonal ≠ jointScore selected selected crossed := by
  constructor
  · intro i; fin_cases i <;> norm_num [Fin.sum_univ_two, diagonal, crossed]
  constructor
  · intro j; fin_cases j <;> norm_num [Fin.sum_univ_two, diagonal, crossed]
  · norm_num [jointScore, Fin.sum_univ_two, diagonal, crossed, selected]

end ALLIS.Q7B
