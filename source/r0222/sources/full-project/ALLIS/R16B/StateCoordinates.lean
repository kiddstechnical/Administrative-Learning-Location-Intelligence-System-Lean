import ALLISR16A

/-! R16B: partial named coordinates and exact real completion semantics.
Source anchor: Q8CM static StateVector.dimensions and get_state projection.
A chart is a proposed fixed finite index type, not an adopted live schema.
No claim of exact floating-point conversion, state service authorization,
transition correspondence, or a named-domain Hilbert subspace. -/
namespace ALLIS.R16B
noncomputable section

abbrev PartialState (ι : Type) := ι → Option ℝ
abbrev StateCarrier (ι : Type) := EuclideanSpace ℝ ι

def Completion {ι : Type} (s : PartialState ι) (x : ι → ℝ) : Prop :=
  ∀ i v, s i = some v → x i = v

def fillZero {ι : Type} (s : PartialState ι) : ι → ℝ :=
  fun i => (s i).getD 0

def restrict {ι : Type} (keep : ι → Bool) (s : PartialState ι) : PartialState ι :=
  fun i => if keep i then s i else none

theorem finite_chart_complete (ι : Type) [Fintype ι] :
    CompleteSpace (StateCarrier ι) := by infer_instance

theorem finite_chart_dimension (ι : Type) [Fintype ι] :
    Module.finrank ℝ (StateCarrier ι) = Fintype.card ι := by simp [StateCarrier]

theorem fillZero_is_completion {ι : Type} (s : PartialState ι) :
    Completion s (fillZero s) := by
  intro i v h
  simp [fillZero, h]

theorem total_observations_unique {ι : Type} (s : PartialState ι)
    (total : ∀ i, ∃ v, s i = some v) (x y : ι → ℝ)
    (hx : Completion s x) (hy : Completion s y) : x = y := by
  funext i
  obtain ⟨v, hv⟩ := total i
  exact (hx i v hv).trans (hy i v hv).symm

theorem missing_coordinate_two_completions {ι : Type} (s : PartialState ι)
    (i : ι) (h : s i = none) :
    ∃ x y : ι → ℝ, Completion s x ∧ Completion s y ∧ x i ≠ y i := by
  classical
  refine ⟨fillZero s, fun j => if j = i then 1 else fillZero s j,
    fillZero_is_completion s, ?_, ?_⟩
  · intro j v hv
    by_cases hj : j = i
    · subst j
      rw [h] at hv
      simp at hv
    · simpa [hj] using fillZero_is_completion s j v hv
  · simp [fillZero, h]

theorem zero_fill_not_injective (ι : Type) (i : ι) :
    ¬ Function.Injective (fillZero : PartialState ι → (ι → ℝ)) := by
  intro hinj
  have he : fillZero (fun _ : ι => none) = fillZero (fun _ : ι => some 0) := by
    funext j
    rfl
  have he' := congrFun (hinj he) i
  simp at he'

theorem restriction_preserves_completion {ι : Type} (keep : ι → Bool)
    (s : PartialState ι) (x : ι → ℝ) (hx : Completion s x) :
    Completion (restrict keep s) x := by
  intro i v h
  cases hk : keep i with
  | false => simp [restrict, hk] at h
  | true => exact hx i v (by simpa [restrict, hk] using h)

theorem restriction_idempotent {ι : Type} (keep : ι → Bool) (s : PartialState ι) :
    restrict keep (restrict keep s) = restrict keep s := by
  funext i
  cases hk : keep i <;> simp [restrict, hk]

end
end ALLIS.R16B
