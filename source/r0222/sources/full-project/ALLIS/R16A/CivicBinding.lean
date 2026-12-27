import ALLISR16

/-!
R16A: exact, interaction-bound four-domain composition specification.
The existing R15 civicGate is an abstract predicate over external evidence.
This additive relational refinement binds that evidence to the full typed
observation tuple and the active interaction. It does not infer authority
from equality, implement IO, assign actual carriers to named domains, or
authorize disclosure/JCP admission. No decidable equality on real carriers
is assumed. Tensor collisions are not privacy guarantees.
-/
namespace ALLIS.R16A
open ALLIS.Computational.HilbertFoundations
open ALLIS.Computational.TensorComposition
open ALLIS.Computational.CognitiveComposition (InteractionKey)
open ALLIS.ProductionClosure
noncomputable section

structure CivicInputs (A B T P : Type) where
  app : Observation .hApp A
  geo : Observation .hGeo B
  time : Observation .hT T
  people : Observation .hPeople P

structure BoundEvidence (A B T P : Type) where
  interaction : InteractionKey
  inputs : CivicInputs A B T P
  base : CivicEvidence

def Admitted {A B T P : Type} (active : Cutover.ConfigKey)
    (k : InteractionKey) (i : CivicInputs A B T P)
    (e : BoundEvidence A B T P) : Prop :=
  k.config = active ∧ e.interaction = k ∧ e.inputs = i ∧ civicGate e.base = true

variable {A B T P : Type}
variable [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
variable [AddCommGroup T] [Module ℝ T] [AddCommGroup P] [Module ℝ P]

def BoundComposition (active : Cutover.ConfigKey) (k : InteractionKey)
    (i : CivicInputs A B T P) (e : BoundEvidence A B T P)
    (v : CivicTensor A B T P) : Prop :=
  Admitted active k i e ∧ composeCivic i.app i.geo i.time i.people e.base = some v

-- This is an explicit limitation of the abstract R15 gate: the gate alone
-- imposes no equality constraint on the four observation arguments.
theorem unbound_accepts_any_inputs (i : CivicInputs A B T P) (e : CivicEvidence)
    (h : civicGate e = true) :
    composeCivic i.app i.geo i.time i.people e =
      some (civicPure i.app.value i.geo.value i.time.value i.people.value) := by
  simp [composeCivic, h]

theorem admitted_compose (active : Cutover.ConfigKey) (k : InteractionKey)
    (i : CivicInputs A B T P) (e : BoundEvidence A B T P)
    (h : Admitted active k i e) :
    BoundComposition active k i e
      (civicPure i.app.value i.geo.value i.time.value i.people.value) :=
  ⟨h, unbound_accepts_any_inputs i e.base h.2.2.2⟩

theorem bound_exact (active : Cutover.ConfigKey) (k : InteractionKey)
    (i : CivicInputs A B T P) (e : BoundEvidence A B T P)
    (v : CivicTensor A B T P) (h : BoundComposition active k i e v) :
    k.config = active ∧ e.interaction = k ∧ e.inputs = i ∧ civicGate e.base = true :=
  h.1

theorem composition_result_exact (active : Cutover.ConfigKey) (k : InteractionKey)
    (i : CivicInputs A B T P) (e : BoundEvidence A B T P)
    (v : CivicTensor A B T P) (h : BoundComposition active k i e v) :
    v = civicPure i.app.value i.geo.value i.time.value i.people.value := by
  have hv := h.2
  rw [unbound_accepts_any_inputs i e.base h.1.2.2.2] at hv
  exact (Option.some.inj hv).symm

theorem same_evidence_unique_inputs (active : Cutover.ConfigKey) (k : InteractionKey)
    (i j : CivicInputs A B T P) (e : BoundEvidence A B T P)
    (v w : CivicTensor A B T P)
    (h : BoundComposition active k i e v) (hj : BoundComposition active k j e w) :
    i = j :=
  h.1.2.2.1.symm.trans hj.1.2.2.1

theorem people_substitution_denied (active : Cutover.ConfigKey) (k : InteractionKey)
    (i : CivicInputs A B T P) (e : BoundEvidence A B T P)
    (v : CivicTensor A B T P) (h : e.inputs.people ≠ i.people) :
    ¬ BoundComposition active k i e v := by
  intro hc
  exact h (congrArg (fun x : CivicInputs A B T P => x.people) hc.1.2.2.1)

theorem stale_configuration_denied (active : Cutover.ConfigKey) (k : InteractionKey)
    (i : CivicInputs A B T P) (e : BoundEvidence A B T P)
    (v : CivicTensor A B T P) (h : k.config ≠ active) :
    ¬ BoundComposition active k i e v := by
  intro hc
  exact h hc.1.1

-- If a time factor vanishes, the pure tensor contains no distinguishing
-- information about which people vector was supplied. This does not imply
-- confidentiality for nonzero factors or for other outputs of the system.
theorem zero_time_erases_people (a : A) (b : B) (p q : P) :
    civicPure a b (0 : T) p = civicPure a b (0 : T) q := by
  simp [civicPure]

end
end ALLIS.R16A
