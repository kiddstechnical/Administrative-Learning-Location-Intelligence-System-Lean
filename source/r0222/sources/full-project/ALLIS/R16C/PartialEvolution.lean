import ALLISR16B

/-! R16C: exact translation of partial real observations and a conditional
bridge to the existing Q7C integer candidate transition. No rounding model,
new permission, live state service correspondence, or truth claim. Q7C is
public-only; this module does not extend its scope to protected records. -/
namespace ALLIS.R16C
open ALLIS.R16B
open scoped BigOperators
noncomputable section

def translate {ι : Type} (s : PartialState ι) (d : ι → ℝ) : PartialState ι :=
  fun i => (s i).map (fun v => v + d i)

theorem translate_none_iff {ι : Type} (s : PartialState ι) (d : ι → ℝ) (i : ι) :
    translate s d i = none ↔ s i = none := by
  cases hi : s i <;> simp [translate, hi]

theorem translate_completion_iff {ι : Type} (s : PartialState ι)
    (d x : ι → ℝ) : Completion (translate s d) (fun i => x i + d i) ↔ Completion s x := by
  constructor
  · intro h i v hi
    have hv : translate s d i = some (v + d i) := by simp [translate, hi]
    exact add_right_cancel (h i (v + d i) hv)
  · intro h i v hv
    cases hi : s i with
    | none => simp [translate, hi] at hv
    | some a =>
      have he : a + d i = v := by simpa [translate, hi] using hv
      change x i + d i = v
      rw [h i a hi, he]

theorem translate_exact_image {ι : Type} (s : PartialState ι) (d y : ι → ℝ) :
    Completion (translate s d) y ↔ ∃ x : ι → ℝ, Completion s x ∧ y = (fun i => x i + d i) := by
  constructor
  · intro h
    let x : ι → ℝ := fun i => y i - d i
    have hx : (fun i => x i + d i) = y := by
      funext i
      exact sub_add_cancel (y i) (d i)
    refine ⟨x, (translate_completion_iff s d x).mp ?_, hx.symm⟩
    rw [hx]
    exact h
  · rintro ⟨x, hx, rfl⟩
    exact (translate_completion_iff s d x).mpr hx

def realScore {ι : Type} [Fintype ι] (x c : ι → ℝ) : ℝ := ∑ i, x i * c i

theorem score_agrees_when_missing_zero {ι : Type} [Fintype ι]
    (s : PartialState ι) (x y c : ι → ℝ)
    (hx : Completion s x) (hy : Completion s y)
    (hz : ∀ i, s i = none → c i = 0) : realScore x c = realScore y c := by
  unfold realScore
  apply Finset.sum_congr rfl
  intro i _
  cases hi : s i with
  | none => simp [hz i hi]
  | some v => rw [hx i v hi, hy i v hi]

theorem missing_active_score_ambiguity {ι : Type} [Fintype ι]
    (s : PartialState ι) (c : ι → ℝ) (i : ι) (hi : s i = none) (hc : c i ≠ 0) :
    ∃ x y : ι → ℝ, Completion s x ∧ Completion s y ∧ realScore x c ≠ realScore y c := by
  classical
  let x := fillZero s
  let y : ι → ℝ := fun j => if j = i then x j + 1 else x j
  have hx : Completion s x := fillZero_is_completion s
  have hy : Completion s y := by
    intro j v hj
    by_cases hji : j = i
    · subst j
      rw [hi] at hj
      simp at hj
    · simpa [y, hji] using hx j v hj
  have hdiff : realScore y c - realScore x c = c i := by
    unfold realScore
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp [y] <;> ring
    · intro j _ hj
      simp [y, hj]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  refine ⟨x, y, hx, hy, ?_⟩
  intro he
  apply hc
  rw [he, sub_self] at hdiff
  exact hdiff.symm

theorem integer_score_cast {ι : Type} [Fintype ι] (x c : ι → ℤ) :
    (ALLIS.Q7C.responseScore x c : ℝ) = realScore (fun i => (x i : ℝ)) (fun i => (c i : ℝ)) := by
  simp only [ALLIS.Q7C.responseScore, realScore, Int.cast_sum, Int.cast_mul]

theorem step_translates_completion {ι κ : Type} [Fintype ι]
    (r : ALLIS.Q7B.Request) (e : ALLIS.Q7B.Evidence)
    (st out : ALLIS.Q7C.Working ι κ) (expected : Nat) (delta : ι → ℤ) (a : Bool)
    (s : PartialState ι) (hs : Completion s (fun i => (st.s i : ℝ)))
    (hstep : ALLIS.Q7C.step r e st expected delta a = some out) :
    Completion (translate s (fun i => (delta i : ℝ))) (fun i => (out.s i : ℝ)) := by
  rw [(ALLIS.Q7C.step_success r e st out expected delta a hstep).2]
  change Completion (translate s (fun i => (delta i : ℝ))) (fun i => ((st.s i + delta i : ℤ) : ℝ))
  simpa only [Int.cast_add] using
    (translate_completion_iff s (fun i => (delta i : ℝ)) (fun i => (st.s i : ℝ))).mpr hs

theorem step_score_determined {ι κ : Type} [Fintype ι] [Fintype κ]
    (r : ALLIS.Q7B.Request) (e : ALLIS.Q7B.Evidence)
    (st out : ALLIS.Q7C.Working ι κ) (expected : Nat) (delta : ι → ℤ) (a : Bool)
    (s : PartialState ι) (y : ι → ℝ)
    (hs : Completion s (fun i => (st.s i : ℝ)))
    (hy : Completion (translate s (fun i => (delta i : ℝ))) y)
    (hz : ∀ i, s i = none → st.response i = 0)
    (hc : ALLIS.Q7C.consistent st)
    (hstep : ALLIS.Q7C.step r e st expected delta a = some out) :
    realScore y (fun i => (out.response i : ℝ)) = (out.score : ℝ) := by
  have hcomp := step_translates_completion r e st out expected delta a s hs hstep
  have hresponse := (ALLIS.Q7C.step_retains_source r e st out expected delta a hstep).2.2.2.1
  have hzero : ∀ i, translate s (fun j => (delta j : ℝ)) i = none → (out.response i : ℝ) = 0 := by
    intro i hi
    rw [hresponse, hz i ((translate_none_iff s (fun j => (delta j : ℝ)) i).mp hi), Int.cast_zero]
  have hcons := ALLIS.Q7C.step_consistent r e st out expected delta a hc hstep
  calc
    realScore y (fun i => (out.response i : ℝ)) =
        realScore (fun i => (out.s i : ℝ)) (fun i => (out.response i : ℝ)) :=
      score_agrees_when_missing_zero _ _ _ _ hy hcomp hzero
    _ = (ALLIS.Q7C.responseScore out.s out.response : ℝ) := (integer_score_cast out.s out.response).symm
    _ = (out.score : ℝ) := by rw [hcons.2]

end
end ALLIS.R16C
