import Geometry

/-! Two-site integer tensor network for a derived request-local joint state.
The immutable admitted relation is separate from the working representation.
Factor witnesses and authorized row operations require external qualification.
This is not a proof of actual cognitive semantics or quantum hardware. -/
namespace ALLIS.Q7E
open ALLIS.Q7B ALLIS.Q7C ALLIS.Q7D
open scoped BigOperators

def expand {ι κ β : Type} [Fintype β] (u : ι → β → ℤ) (v : β → κ → ℤ) : ι → κ → ℤ :=
  fun i j => ∑ a, u i a * v a j

def mix {ι α : Type} [DecidableEq ι] (f : ι → α → ℤ) (dst src : ι) (k : ℤ) : ι → α → ℤ :=
  fun i a => if i = dst then f i a + k * f src a else f i a

theorem mix_expand {ι κ β : Type} [DecidableEq ι] [Fintype β]
    (u : ι → β → ℤ) (v : β → κ → ℤ) (dst src : ι) (k : ℤ) :
    expand (mix u dst src k) v = mix (expand u v) dst src k := by
  funext i j
  by_cases h : i = dst
  · simp only [expand, mix, h, if_true, add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
  · simp [expand, mix, h]

theorem mix_inverse {ι α : Type} [DecidableEq ι] (f : ι → α → ℤ)
    (dst src : ι) (k : ℤ) (h : dst ≠ src) :
    mix (mix f dst src k) dst src (-k) = f := by
  funext i a
  by_cases hi : i = dst
  · subst i
    simp [mix, Ne.symm h] <;> ring
  · simp [mix, hi]

def bondResponse {κ β : Type} [Fintype κ] (v : β → κ → ℤ) (g : κ → ℤ) : β → ℤ :=
  fun a => ∑ j, v a j * g j

def bondScore {ι κ β : Type} [Fintype ι] [Fintype κ] [Fintype β]
    (s : ι → ℤ) (g : κ → ℤ) (u : ι → β → ℤ) (v : β → κ → ℤ) : ℤ :=
  ∑ i, s i * (∑ a, u i a * bondResponse v g a)

theorem bond_response_exact {ι κ β : Type} [Fintype κ] [Fintype β]
    (g : κ → ℤ) (u : ι → β → ℤ) (v : β → κ → ℤ) :
    rowResponse g (expand u v) = fun i => ∑ a, u i a * bondResponse v g a := by
  funext i
  calc
    rowResponse g (expand u v) i = ∑ j, ∑ a, u i a * (v a j * g j) := by
      simp only [rowResponse, expand, Finset.sum_mul, mul_assoc]
    _ = ∑ a, ∑ j, u i a * (v a j * g j) := by rw [Finset.sum_comm]
    _ = ∑ a, u i a * bondResponse v g a := by simp only [bondResponse, Finset.mul_sum]

theorem bond_score_exact {ι κ β : Type} [Fintype ι] [Fintype κ] [Fintype β]
    (s : ι → ℤ) (g : κ → ℤ) (u : ι → β → ℤ) (v : β → κ → ℤ) :
    bondScore s g u v = jointScore s g (expand u v) := by
  rw [contracted_exact]
  change bondScore s g u v = responseScore s (rowResponse g (expand u v))
  rw [bond_response_exact]
  rfl

theorem bond_score_reordered {ι κ β : Type} [Fintype ι] [Fintype κ] [Fintype β]
    (s : ι → ℤ) (g : κ → ℤ) (u : ι → β → ℤ) (v : β → κ → ℤ) :
    bondScore s g u v = ∑ a, (∑ i, s i * u i a) * bondResponse v g a := by
  calc
    bondScore s g u v = ∑ i, ∑ a, (s i * u i a) * bondResponse v g a := by
      simp only [bondScore, Finset.mul_sum, mul_assoc]
    _ = ∑ a, ∑ i, (s i * u i a) * bondResponse v g a := by rw [Finset.sum_comm]
    _ = ∑ a, (∑ i, s i * u i a) * bondResponse v g a := by simp only [Finset.sum_mul]

structure Joint (ι κ β : Type) where
  source : Working ι κ
  revision : Nat
  leftCore : ι → β → ℤ
  rightCore : β → κ → ℤ

def start {ι κ β : Type} (st : Working ι κ) (u : ι → β → ℤ) (v : β → κ → ℤ) : Joint ι κ β :=
  ⟨st, st.revision, u, v⟩

def factorWitness {ι κ β : Type} [Fintype β] (st : Working ι κ)
    (u : ι → β → ℤ) (v : β → κ → ℤ) : Prop := expand u v = st.w

theorem start_exact {ι κ β : Type} [Fintype β] (st : Working ι κ)
    (u : ι → β → ℤ) (v : β → κ → ℤ) (h : factorWitness st u v) :
    expand (start st u v).leftCore (start st u v).rightCore = st.w := h

def advanceJoint {ι κ β : Type} [DecidableEq ι] (st : Joint ι κ β) (dst src : ι) (k : ℤ) : Joint ι κ β :=
  ⟨st.source, st.revision + 1, mix st.leftCore dst src k, st.rightCore⟩

def jointGate {ι κ β : Type} [DecidableEq ι] (r : Request) (e : Evidence) (st : Joint ι κ β)
    (expected : Nat) (dst src : ι) (opAuthorized : Bool) : Bool :=
  gate r e && decide (r.binding = st.source.binding) && decide (expected = st.revision) &&
  decide (dst ≠ src) && opAuthorized

def jointStep {ι κ β : Type} [DecidableEq ι] (r : Request) (e : Evidence) (st : Joint ι κ β)
    (expected : Nat) (dst src : ι) (k : ℤ) (opAuthorized : Bool) : Option (Joint ι κ β) :=
  if jointGate r e st expected dst src opAuthorized then some (advanceJoint st dst src k) else none

theorem joint_success {ι κ β : Type} [DecidableEq ι] (r : Request) (e : Evidence)
    (st out : Joint ι κ β) (expected : Nat) (dst src : ι) (k : ℤ) (a : Bool)
    (h : jointStep r e st expected dst src k a = some out) :
    jointGate r e st expected dst src a = true ∧ out = advanceJoint st dst src k := by
  by_cases hg : jointGate r e st expected dst src a = true
  · have hv : advanceJoint st dst src k = out := by simpa [jointStep, hg] using h
    exact ⟨hg, hv.symm⟩
  · simp [jointStep, hg] at h

theorem joint_transition_exact {ι κ β : Type} [DecidableEq ι] [Fintype β] (r : Request) (e : Evidence)
    (st out : Joint ι κ β) (expected : Nat) (dst src : ι) (k : ℤ) (a : Bool)
    (h : jointStep r e st expected dst src k a = some out) :
    expand out.leftCore out.rightCore = mix (expand st.leftCore st.rightCore) dst src k := by
  rw [(joint_success r e st out expected dst src k a h).2]
  exact mix_expand st.leftCore st.rightCore dst src k

theorem joint_retains_source {ι κ β : Type} [DecidableEq ι] (r : Request) (e : Evidence)
    (st out : Joint ι κ β) (expected : Nat) (dst src : ι) (k : ℤ) (a : Bool)
    (h : jointStep r e st expected dst src k a = some out) :
    out.source = st.source ∧ out.rightCore = st.rightCore ∧ out.revision = st.revision + 1 := by
  rw [(joint_success r e st out expected dst src k a h).2]
  exact ⟨rfl, rfl, rfl⟩

theorem stale_joint_denied {ι κ β : Type} [DecidableEq ι] (r : Request) (e : Evidence)
    (st : Joint ι κ β) (expected : Nat) (dst src : ι) (k : ℤ) (a : Bool) (h : expected ≠ st.revision) :
    jointStep r e st expected dst src k a = none := by simp [jointStep, jointGate, h]

theorem revoked_joint_denied {ι κ β : Type} [DecidableEq ι] (r : Request) (e : Evidence)
    (st : Joint ι κ β) (expected : Nat) (dst src : ι) (k : ℤ) (a : Bool) (h : e.notRevoked = false) :
    jointStep r e st expected dst src k a = none := by simp [jointStep, jointGate, gate, h]

theorem unauthorized_joint_denied {ι κ β : Type} [DecidableEq ι] (r : Request) (e : Evidence)
    (st : Joint ι κ β) (expected : Nat) (dst src : ι) (k : ℤ) :
    jointStep r e st expected dst src k false = none := by simp [jointStep, jointGate]

theorem same_row_denied {ι κ β : Type} [DecidableEq ι] (r : Request) (e : Evidence)
    (st : Joint ι κ β) (expected : Nat) (dst : ι) (k : ℤ) (a : Bool) :
    jointStep r e st expected dst dst k a = none := by simp [jointStep, jointGate]

end ALLIS.Q7E
