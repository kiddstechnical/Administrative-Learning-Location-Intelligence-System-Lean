import JointEvolution

/-! Q7F: exact two-dimensional internal bond shear, its inverse, and its
compatibility with Q7E row evolution and Q7D feature reindexing. This is
classical gauge freedom of factors, not physical gauge theory. -/
namespace ALLIS.Q7F
open ALLIS.Q7B ALLIS.Q7C ALLIS.Q7D ALLIS.Q7E
open scoped BigOperators

def leftGauge {ι : Type} (u : ι → Fin 2 → ℤ) (k : ℤ) : ι → Fin 2 → ℤ :=
  fun i a => if a = 0 then u i 0 else u i 1 + k * u i 0

def rightGauge {κ : Type} (v : Fin 2 → κ → ℤ) (k : ℤ) : Fin 2 → κ → ℤ :=
  fun a j => if a = 0 then v 0 j - k * v 1 j else v 1 j

theorem gauge_expand {ι κ : Type} (u : ι → Fin 2 → ℤ) (v : Fin 2 → κ → ℤ) (k : ℤ) :
    expand (leftGauge u k) (rightGauge v k) = expand u v := by
  funext i j
  simp [expand, leftGauge, rightGauge, Fin.sum_univ_two] <;> ring

theorem left_gauge_inverse {ι : Type} (u : ι → Fin 2 → ℤ) (k : ℤ) :
    leftGauge (leftGauge u k) (-k) = u := by
  funext i a
  fin_cases a <;> simp [leftGauge] <;> ring

theorem right_gauge_inverse {κ : Type} (v : Fin 2 → κ → ℤ) (k : ℤ) :
    rightGauge (rightGauge v k) (-k) = v := by
  funext a j
  fin_cases a <;> simp [rightGauge] <;> ring

theorem gauge_score {ι κ : Type} [Fintype ι] [Fintype κ]
    (s : ι → ℤ) (g : κ → ℤ) (u : ι → Fin 2 → ℤ) (v : Fin 2 → κ → ℤ) (k : ℤ) :
    bondScore s g (leftGauge u k) (rightGauge v k) = bondScore s g u v := by
  rw [bond_score_exact, bond_score_exact, gauge_expand]

theorem gauge_mix_commute {ι : Type} [DecidableEq ι] (u : ι → Fin 2 → ℤ)
    (dst src : ι) (k t : ℤ) :
    leftGauge (mix u dst src t) k = mix (leftGauge u k) dst src t := by
  funext i a
  fin_cases a <;> by_cases h : i = dst <;> simp [leftGauge, mix, h] <;> ring

theorem gauge_reindex_commute {κ ν : Type} (p : ν ≃ κ) (v : Fin 2 → κ → ℤ) (k : ℤ) :
    rightGauge (reindexW p v) k = reindexW p (rightGauge v k) := by
  funext a j
  by_cases h : a = 0 <;> simp [rightGauge, reindexW, h]

theorem expand_reindex {ι κ ν β : Type} [Fintype β] (p : ν ≃ κ)
    (u : ι → β → ℤ) (v : β → κ → ℤ) :
    expand u (reindexW p v) = reindexW p (expand u v) := by
  rfl

theorem combined_score {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    (p : ν ≃ κ) (s : ι → ℤ) (g : κ → ℤ)
    (u : ι → Fin 2 → ℤ) (v : Fin 2 → κ → ℤ) (k : ℤ) :
    bondScore s (reindexG p g) (leftGauge u k) (reindexW p (rightGauge v k)) =
      bondScore s g u v := by
  rw [bond_score_exact, bond_score_exact, expand_reindex, gauge_expand, joint_invariant]

-- A gauge step changes the representation, not the represented relation.
-- The external Boolean is a placeholder for an exact-operation authorization.
def gaugeGate {ι κ : Type} (r : Request) (e : Evidence) (st : Joint ι κ (Fin 2))
    (expected : Nat) (authorized : Bool) : Bool :=
  gate r e && decide (r.binding = st.source.binding) && decide (expected = st.revision) && authorized

def advanceGauge {ι κ : Type} (st : Joint ι κ (Fin 2)) (k : ℤ) : Joint ι κ (Fin 2) :=
  ⟨st.source, st.revision + 1, leftGauge st.leftCore k, rightGauge st.rightCore k⟩

def gaugeStep {ι κ : Type} (r : Request) (e : Evidence) (st : Joint ι κ (Fin 2))
    (expected : Nat) (k : ℤ) (authorized : Bool) : Option (Joint ι κ (Fin 2)) :=
  if gaugeGate r e st expected authorized then some (advanceGauge st k) else none

theorem gauge_success {ι κ : Type} (r : Request) (e : Evidence) (st out : Joint ι κ (Fin 2))
    (expected : Nat) (k : ℤ) (a : Bool) (h : gaugeStep r e st expected k a = some out) :
    gaugeGate r e st expected a = true ∧ out = advanceGauge st k := by
  by_cases hg : gaugeGate r e st expected a = true
  · have hv : advanceGauge st k = out := by simpa [gaugeStep, hg] using h
    exact ⟨hg, hv.symm⟩
  · simp [gaugeStep, hg] at h

theorem gauge_preserves_relation {ι κ : Type} (r : Request) (e : Evidence)
    (st out : Joint ι κ (Fin 2)) (expected : Nat) (k : ℤ) (a : Bool)
    (h : gaugeStep r e st expected k a = some out) :
    expand out.leftCore out.rightCore = expand st.leftCore st.rightCore := by
  rw [(gauge_success r e st out expected k a h).2]
  exact gauge_expand st.leftCore st.rightCore k

theorem gauge_retains_source {ι κ : Type} (r : Request) (e : Evidence)
    (st out : Joint ι κ (Fin 2)) (expected : Nat) (k : ℤ) (a : Bool)
    (h : gaugeStep r e st expected k a = some out) :
    out.source = st.source ∧ out.revision = st.revision + 1 := by
  rw [(gauge_success r e st out expected k a h).2]
  exact ⟨rfl, rfl⟩

theorem stale_gauge_denied {ι κ : Type} (r : Request) (e : Evidence)
    (st : Joint ι κ (Fin 2)) (expected : Nat) (k : ℤ) (a : Bool) (h : expected ≠ st.revision) :
    gaugeStep r e st expected k a = none := by simp [gaugeStep, gaugeGate, h]

theorem revoked_gauge_denied {ι κ : Type} (r : Request) (e : Evidence)
    (st : Joint ι κ (Fin 2)) (expected : Nat) (k : ℤ) (a : Bool) (h : e.notRevoked = false) :
    gaugeStep r e st expected k a = none := by simp [gaugeStep, gaugeGate, gate, h]

theorem unauthorized_gauge_denied {ι κ : Type} (r : Request) (e : Evidence)
    (st : Joint ι κ (Fin 2)) (expected : Nat) (k : ℤ) :
    gaugeStep r e st expected k false = none := by simp [gaugeStep, gaugeGate]

end ALLIS.Q7F
