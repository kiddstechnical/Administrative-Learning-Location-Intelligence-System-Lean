import CostModel

/-! Q6C: conditional exact-real score error certificates and decision margins.
The error budgets are mathematical quantities, not a cheap estimator or an
implemented compression algorithm. No floating-point or runtime claims. -/
namespace ALLIS.Q6C
open scoped BigOperators
open ALLIS.Q6B
noncomputable section

def absBudget {ι : Type} [Fintype ι] (v : ι → ℝ) : ℝ := ∑ i, |v i|

def weightedError {ι : Type} [Fintype ι] (x x' y : ι → ℝ) : ℝ :=
  absBudget (fun i => (x i - x' i) * y i)

theorem sum_abs_bound {ι : Type} [Fintype ι] (v : ι → ℝ) :
    |∑ i, v i| ≤ absBudget v := by
  apply abs_le.mpr
  constructor
  · have h : (∑ i : ι, -|v i|) ≤ ∑ i : ι, v i :=
      Finset.sum_le_sum (fun i _ => neg_abs_le (v i))
    simpa only [absBudget, Finset.sum_neg_distrib] using h
  · exact Finset.sum_le_sum (fun i _ => le_abs_self (v i))

theorem dot_comm {ι : Type} [Fintype ι] (x y : ι → ℝ) : dot x y = dot y x := by
  simp only [dot, mul_comm]

theorem dot_sub_left {ι : Type} [Fintype ι] (x x' y : ι → ℝ) :
    dot x y - dot x' y = ∑ i, (x i - x' i) * y i := by
  simp only [dot, sub_mul, Finset.sum_sub_distrib]

theorem dot_error_bound {ι : Type} [Fintype ι] (x x' y : ι → ℝ) :
    |dot x y - dot x' y| ≤ weightedError x x' y := by
  rw [dot_sub_left]
  exact sum_abs_bound (fun i => (x i - x' i) * y i)

theorem uniform_error_bound {ι : Type} [Fintype ι] (x x' y : ι → ℝ)
    (ε M : ℝ) (hε : 0 ≤ ε) (hx : ∀ i, |x i - x' i| ≤ ε)
    (hy : ∀ i, |y i| ≤ M) :
    weightedError x x' y ≤ (Fintype.card ι : ℝ) * (ε * M) := by
  calc
    weightedError x x' y ≤ ∑ _i : ι, ε * M := by
      unfold weightedError absBudget
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul (hx i) (hy i) (abs_nonneg _) hε
    _ = (Fintype.card ι : ℝ) * (ε * M) := by simp [nsmul_eq_mul]

theorem uniform_dot_error {ι : Type} [Fintype ι] (x x' y : ι → ℝ)
    (ε M : ℝ) (hε : 0 ≤ ε) (hx : ∀ i, |x i - x' i| ≤ ε)
    (hy : ∀ i, |y i| ≤ M) :
    |dot x y - dot x' y| ≤ (Fintype.card ι : ℝ) * (ε * M) :=
  le_trans (dot_error_bound x x' y) (uniform_error_bound x x' y ε M hε hx hy)

theorem dot_two_sided_error {ι : Type} [Fintype ι] (x x' y y' : ι → ℝ) :
    |dot x y - dot x' y'| ≤ weightedError x x' y + weightedError y y' x' := by
  have h1 := dot_error_bound x x' y
  have h2 : |dot x' y - dot x' y'| ≤ weightedError y y' x' := by
    rw [dot_comm x' y, dot_comm x' y']
    exact dot_error_bound y y' x'
  calc
    |dot x y - dot x' y'| = |(dot x y - dot x' y) + (dot x' y - dot x' y')| := by
      congr 1 <;> ring
    _ ≤ |dot x y - dot x' y| + |dot x' y - dot x' y'| := abs_add_le _ _
    _ ≤ weightedError x x' y + weightedError y y' x' := add_le_add h1 h2

-- A certified score interval is a prerequisite; no claim it is inexpensive.
theorem strict_order_of_margin (a b a' b' ε δ : ℝ)
    (ha : |a - a'| ≤ ε) (hb : |b - b'| ≤ δ) (hm : ε + δ < a - b) :
    b' < a' := by
  have h1 := (abs_le.mp ha).2
  have h2 := (abs_le.mp hb).1
  linarith

theorem threshold_accept_sound (exactScore approxScore ε threshold : ℝ)
    (h : |exactScore - approxScore| ≤ ε) (hm : threshold ≤ approxScore - ε) :
    threshold ≤ exactScore := by
  have h1 := (abs_le.mp h).1
  linarith

theorem threshold_reject_sound (exactScore approxScore ε threshold : ℝ)
    (h : |exactScore - approxScore| ≤ ε) (hm : approxScore + ε < threshold) :
    exactScore < threshold := by
  have h1 := (abs_le.mp h).2
  linarith

theorem touching_margin_tie :
    |(2 : ℝ) - 1| ≤ 1 ∧ |(0 : ℝ) - 1| ≤ 1 ∧
      (2 : ℝ) - 0 = 1 + 1 ∧ ¬ ((1 : ℝ) < 1) := by norm_num

def score4 {d r s : Nat} (f : Fin r → Fin 4 → Fin d → ℝ)
    (g : Fin s → Fin 4 → Fin d → ℝ) : ℝ :=
  ∑ a, ∑ b, dot (f a 0) (g b 0) * dot (f a 1) (g b 1) *
    dot (f a 2) (g b 2) * dot (f a 3) (g b 3)

theorem factorized_score_error {d r s : Nat}
    (x y : Fin d × Fin d × Fin d × Fin d → ℝ)
    (f : Fin r → Fin 4 → Fin d → ℝ) (g : Fin s → Fin 4 → Fin d → ℝ) :
    |dot x y - score4 f g| ≤
      weightedError x (expand (terms4 f)) y +
        weightedError y (expand (terms4 g)) (expand (terms4 f)) := by
  simpa only [score4, factorized_dot4] using
    (dot_two_sided_error x (expand (terms4 f)) y (expand (terms4 g)))

end
end ALLIS.Q6C
