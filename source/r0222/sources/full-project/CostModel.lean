import Regression

/-! Q6B: exact real-coordinate equivalence and a declared arithmetic cost
model. No claim of actual ALLIS representation, hardware time, or novelty.
Each dot uses a zero-seeded accumulation (one multiply and one add per
coordinate); each product uses a one-seeded accumulation (one multiply per
factor); each rank-pair contributes one addition to the result. Coefficients
are absorbed into factors. No preprocessing, memory traffic or governance
cost is implicit in these counts. -/
namespace ALLIS.Q6B
open scoped BigOperators
noncomputable section

-- The same coordinate dot and outer-product idea as R15 TensorComposition,
-- generalized to finite index sets. Real arithmetic, not floating point.
def dot {ι : Type} [Fintype ι] (x y : ι → ℝ) : ℝ := ∑ i, x i * y i

def pure4 {d : Nat} (a b c e : Fin d → ℝ) : Fin d × Fin d × Fin d × Fin d → ℝ :=
  fun i => a i.1 * b i.2.1 * c i.2.2.1 * e i.2.2.2

def expand {ι : Type} {r : Nat} (f : Fin r → ι → ℝ) : ι → ℝ :=
  fun i => ∑ a, f a i

theorem dot_sum_left {ι : Type} [Fintype ι] {r : Nat}
    (f : Fin r → ι → ℝ) (y : ι → ℝ) :
    dot (expand f) y = ∑ a, dot (f a) y := by
  unfold dot expand
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

theorem dot_sum_right {ι : Type} [Fintype ι] {r : Nat}
    (x : ι → ℝ) (g : Fin r → ι → ℝ) :
    dot x (expand g) = ∑ b, dot x (g b) := by
  unfold dot expand
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem rank_dot {ι : Type} [Fintype ι] {r s : Nat}
    (f : Fin r → ι → ℝ) (g : Fin s → ι → ℝ) :
    dot (expand f) (expand g) = ∑ a, ∑ b, dot (f a) (g b) := by
  rw [dot_sum_left]
  apply Finset.sum_congr rfl
  intro a ha
  exact dot_sum_right (f a) g

theorem pure_dot4 {d : Nat} (a b c e w x y z : Fin d → ℝ) :
    dot (pure4 a b c e) (pure4 w x y z) =
      dot a w * dot b x * dot c y * dot e z := by
  calc
    dot (pure4 a b c e) (pure4 w x y z) =
        ∑ i, ∑ j, ∑ k, ∑ l, (a i*w i) * ((b j*x j) * ((c k*y k) * (e l*z l))) := by
      simp only [dot, pure4, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro l hl
      ring
    _ = ∑ i, (a i*w i) * (∑ j, (b j*x j) * (∑ k, (c k*y k) * (∑ l, e l*z l))) := by
      simp only [Finset.mul_sum]
    _ = dot a w * dot b x * dot c y * dot e z := by
      simp only [dot, ← Finset.sum_mul] <;> ring

def terms4 {d r : Nat} (f : Fin r → Fin 4 → Fin d → ℝ) :
    Fin r → (Fin d × Fin d × Fin d × Fin d) → ℝ :=
  fun a => pure4 (f a 0) (f a 1) (f a 2) (f a 3)

theorem factorized_dot4 {d r s : Nat}
    (f : Fin r → Fin 4 → Fin d → ℝ) (g : Fin s → Fin 4 → Fin d → ℝ) :
    dot (expand (terms4 f)) (expand (terms4 g)) =
      ∑ a, ∑ b, dot (f a 0) (g b 0) * dot (f a 1) (g b 1) *
        dot (f a 2) (g b 2) * dot (f a 3) (g b 3) := by
  rw [rank_dot]
  simp only [terms4, pure_dot4]

-- Explicit natural-number loop-cost semantics, not a hardware model.
def loopCost (per : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => loopCost per k + per

theorem loopCost_eq (per k : Nat) : loopCost per k = k * per := by
  induction k with
  | zero => simp [loopCost]
  | succ k ih => simp [loopCost, ih, Nat.succ_mul]

def denseStorage (n d : Nat) : Nat := d ^ n

def factorStorage (n d r : Nat) : Nat := r * n * d

def denseCost (n d : Nat) : Nat := loopCost 2 (denseStorage n d)

def pairCost (n d : Nat) : Nat := loopCost (loopCost 2 d + 1) n + 1

def factorCost (n d r s : Nat) : Nat := loopCost (pairCost n d) (r*s)

theorem denseCost_formula (n d : Nat) : denseCost n d = d^n * 2 := by
  simp [denseCost, denseStorage, loopCost_eq]

theorem factorCost_formula (n d r s : Nat) :
    factorCost n d r s = r*s*(n*(d*2+1)+1) := by
  simp [factorCost, pairCost, loopCost_eq]

theorem factorCost_monotone (n d r s r' s' : Nat) (hr : r ≤ r') (hs : s ≤ s') :
    factorCost n d r s ≤ factorCost n d r' s' := by
  rw [factorCost_formula, factorCost_formula]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hr hs)

theorem factorStorage_monotone (n d r r' : Nat) (h : r ≤ r') :
    factorStorage n d r ≤ factorStorage n d r' := by
  exact Nat.mul_le_mul_right d (Nat.mul_le_mul_right n h)

theorem civic_dense_coordinates : denseStorage 4 384 = 21743271936 := by decide

theorem civic_rank_one_coordinates : factorStorage 4 384 1 = 1536 := by decide

theorem civic_rank_one_arithmetic : factorCost 4 384 1 1 = 3077 := by
  rw [factorCost_formula]

theorem civic_rank_one_advantage : factorCost 4 384 1 1 < denseCost 4 384 := by
  rw [factorCost_formula, denseCost_formula]
  decide

theorem civic_rank_3759_advantage : factorCost 4 384 3759 3759 < denseCost 4 384 := by
  rw [factorCost_formula, denseCost_formula]
  decide

theorem civic_rank_3760_no_advantage : denseCost 4 384 ≤ factorCost 4 384 3760 3760 := by
  rw [factorCost_formula, denseCost_formula]
  decide

theorem civic_equal_rank_threshold (r : Nat) :
    factorCost 4 384 r r < denseCost 4 384 ↔ r ≤ 3759 := by
  constructor
  · intro h
    by_contra hn
    have hr : 3760 ≤ r := by omega
    have hm := factorCost_monotone 4 384 3760 3760 r r hr hr
    have hbad := civic_rank_3760_no_advantage
    omega
  · intro hr
    have hm := factorCost_monotone 4 384 r r 3759 3759 hr hr
    have hgood := civic_rank_3759_advantage
    omega

theorem storage_saving_not_arithmetic_saving :
    factorStorage 4 384 3760 < denseStorage 4 384 ∧
      denseCost 4 384 ≤ factorCost 4 384 3760 3760 := by
  exact ⟨by decide, civic_rank_3760_no_advantage⟩

-- Setup and per-query totals: explicit model for conversion and any additional
-- per-query cost (e.g. governance), not measured runtime costs.
def totalCost (setup per queries : Nat) : Nat := setup + queries * per

theorem amortized_break_even (setup fast dense queries : Nat) (h : fast ≤ dense) :
    totalCost setup fast queries < totalCost 0 dense queries ↔
      setup < queries * (dense-fast) := by
  have he : dense - fast + fast = dense := Nat.sub_add_cancel h
  have hm : queries * (dense-fast) + queries*fast = queries*dense := by
    rw [← Nat.mul_add, he]
  unfold totalCost
  omega

theorem setup_cannot_rescue_slower_query (setup fast dense queries : Nat)
    (h : dense ≤ fast) : totalCost 0 dense queries ≤ totalCost setup fast queries := by
  have hm := Nat.mul_le_mul_left queries h
  unfold totalCost
  omega

end
end ALLIS.Q6B
