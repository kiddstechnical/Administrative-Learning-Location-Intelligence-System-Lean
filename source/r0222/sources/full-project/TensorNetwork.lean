import CachedCertificate

/-! Q6H: finite real coordinate tensor-train transfer identities. No quantum
hardware, physical entanglement, TT-SVD, minimal-rank or runtime claim. -/
namespace ALLIS.Q6H
open ALLIS.Q6B
open scoped BigOperators
noncomputable section

def pure2 {ι κ : Type} (x : ι → ℝ) (y : κ → ℝ) : ι × κ → ℝ :=
  fun p => x p.1 * y p.2

theorem pure2_dot {ι κ : Type} [Fintype ι] [Fintype κ]
    (x y : ι → ℝ) (a b : κ → ℝ) :
    dot (pure2 x a) (pure2 y b) = dot x y * dot a b := by
  calc
    dot (pure2 x a) (pure2 y b) = ∑ i, ∑ j, (x i * y i) * (a j * b j) := by
      simp only [dot, pure2, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = dot x y * dot a b := by
      simp only [dot, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]

-- The prefix functions are denotational, not a dense execution requirement.
def extend {ι κ : Type} {r s : Nat} (x : Fin r → ι → ℝ)
    (a : Fin r → Fin s → κ → ℝ) (u : Fin s) : ι × κ → ℝ :=
  expand (fun p => pure2 (x p) (a p u))

def transfer {κ : Type} [Fintype κ] {r s t v : Nat}
    (e : Fin r → Fin s → ℝ) (a : Fin r → Fin t → κ → ℝ)
    (b : Fin s → Fin v → κ → ℝ) (u : Fin t) (w : Fin v) : ℝ :=
  ∑ p, ∑ q, e p q * dot (a p u) (b q w)

theorem transfer_exact {ι κ : Type} [Fintype ι] [Fintype κ]
    {r s t v : Nat} (x : Fin r → ι → ℝ) (y : Fin s → ι → ℝ)
    (a : Fin r → Fin t → κ → ℝ) (b : Fin s → Fin v → κ → ℝ)
    (u : Fin t) (w : Fin v) :
    dot (extend x a u) (extend y b w) = transfer (fun p q => dot (x p) (y q)) a b u w := by
  unfold extend transfer
  rw [rank_dot]
  simp only [pure2_dot]

theorem transfer_twice {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    {r s t v h k : Nat} (x : Fin r → ι → ℝ) (y : Fin s → ι → ℝ)
    (a : Fin r → Fin t → κ → ℝ) (b : Fin s → Fin v → κ → ℝ)
    (c : Fin t → Fin h → μ → ℝ) (d : Fin v → Fin k → μ → ℝ)
    (u : Fin h) (w : Fin k) :
    dot (extend (extend x a) c u) (extend (extend y b) d w) =
      transfer (transfer (fun p q => dot (x p) (y q)) a b) c d u w := by
  simp only [transfer_exact]

-- Reassociate a local transfer into two matrix multiplications per coordinate.
theorem transfer_reorder {κ : Type} [Fintype κ] {r s t v : Nat}
    (e : Fin r → Fin s → ℝ) (a : Fin r → Fin t → κ → ℝ)
    (b : Fin s → Fin v → κ → ℝ) (u : Fin t) (w : Fin v) :
    transfer e a b u w = ∑ i, ∑ p, a p u i * (∑ q, e p q * b q w i) := by
  calc
    transfer e a b u w = ∑ p, ∑ q, ∑ i, e p q * (a p u i * b q w i) := by
      simp only [transfer, dot, Finset.mul_sum]
    _ = ∑ p, ∑ i, ∑ q, e p q * (a p u i * b q w i) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ p, ∑ q, e p q * (a p u i * b q w i) := by
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ p, a p u i * (∑ q, e p q * b q w i) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      ring

end

-- Four open-boundary cores, internal bond dimensions a,b,c.
def storage4 (d a b c : Nat) : Nat := d*a + d*a*b + d*b*c + d*c

theorem storage_equal (d chi : Nat) : storage4 d chi chi chi = d*(2*chi+2*chi^2) := by
  unfold storage4
  ring

theorem storage_rank_one (d : Nat) : storage4 d 1 1 1 = 4*d := by
  unfold storage4
  ring

-- Two-stage transfer: E B_i, then A_i^T (E B_i), accumulating in i.
-- Each multiply-accumulate counts two unit arithmetic operations.
def transferWork (d lx ly rx ry : Nat) : Nat := 2*d*(lx*ly*ry+lx*rx*ry)

def work4 (d chi : Nat) : Nat := transferWork d 1 1 chi chi +
  transferWork d chi chi chi chi + transferWork d chi chi chi chi +
  transferWork d chi chi 1 1

theorem work_equal (d chi : Nat) : work4 d chi = 4*d*(chi+chi^2+2*chi^3) := by
  unfold work4 transferWork
  ring

theorem rank_one_work (d : Nat) : work4 d 1 = 16*d := by
  unfold work4 transferWork
  ring

theorem civic_storage_8 : storage4 384 8 8 8 = 55296 := by decide

theorem civic_work_8 : work4 384 8 = 1683456 := by decide

end ALLIS.Q6H
