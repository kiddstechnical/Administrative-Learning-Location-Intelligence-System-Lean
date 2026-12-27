import Mathlib

noncomputable section

/-
H384 geometry + normalization candidate.

Candidate only.
Not adopted into the qualified ALLIS formal repository.

This file extends the already-qualified carrier semantics with:

  * exact coordinate count
  * exact finrank
  * explicit coordinate-wise real inner product
  * squared Euclidean norm as coordinate-square sum
  * induced metric relation
  * explicit normalization predicate
  * explicit zero-vector normalization behavior
  * nonzero normalization theorem
  * normalization idempotence on already-normalized vectors

It does NOT establish runtime producer normalization,
floating-point correspondence, named H_* subspaces,
JCP admission, or governance authority.
-/

namespace ALLIS.H384Candidate

/-- Canonical 384-dimensional real Euclidean carrier. -/
abbrev H384 : Type :=
  EuclideanSpace ℝ (Fin 384)

/-- H384 has exactly 384 coordinate indices. -/
theorem coordinate_count :
    Fintype.card (Fin 384) = 384 := by
  simp

/-- H384 has real vector-space dimension exactly 384. -/
theorem finrank_eq_384 :
    Module.finrank ℝ H384 = 384 := by
  simp

/--
The H384 inner product is exactly the standard
coordinate-wise real Euclidean inner product.
-/
theorem inner_eq_coordinate_sum
    (x y : H384) :
    inner ℝ x y =
      ∑ i : Fin 384, x.ofLp i * y.ofLp i := by
  simpa [dotProduct, mul_comm] using
    (EuclideanSpace.inner_eq_star_dotProduct x y)

/--
The squared H384 norm is induced by the real inner product.
-/
theorem norm_sq_is_inner
    (x : H384) :
    ‖x‖ ^ 2 = inner ℝ x x := by
  simpa using
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) x)

/--
The squared H384 Euclidean norm is exactly the sum of
the squared coordinate values.
-/
theorem norm_sq_eq_coordinate_square_sum
    (x : H384) :
    ‖x‖ ^ 2 =
      ∑ i : Fin 384, (x.ofLp i) ^ 2 := by
  rw [norm_sq_is_inner, inner_eq_coordinate_sum]
  simp [pow_two]

/--
The H384 metric is induced by the Euclidean norm.
-/
theorem distance_is_norm_difference
    (x y : H384) :
    dist x y = ‖x - y‖ := by
  exact dist_eq_norm x y

/--
A vector is normalized exactly when its Euclidean norm is one.
-/
def Normalized
    (x : H384) : Prop :=
  ‖x‖ = 1

/--
Normalization is explicit about the zero-vector edge case.

Zero maps to zero.

A nonzero vector is scaled by the reciprocal of its norm.
-/
def normalize
    (x : H384) : H384 :=
  if h : x = 0 then
    0
  else
    (‖x‖)⁻¹ • x

/-- The normalization predicate exposes its exact meaning. -/
theorem normalized_iff_norm_eq_one
    (x : H384) :
    Normalized x ↔ ‖x‖ = 1 := by
  rfl

/-- The zero vector is not normalized. -/
theorem zero_not_normalized :
    ¬ Normalized (0 : H384) := by
  simp [Normalized]

/-- Normalizing zero explicitly returns zero. -/
theorem normalize_zero :
    normalize (0 : H384) = 0 := by
  simp [normalize]

/--
Every nonzero H384 vector normalizes to Euclidean norm one.
-/
theorem normalize_nonzero_has_norm_one
    (x : H384)
    (hx : x ≠ 0) :
    Normalized (normalize x) := by

  have hnorm :
      ‖x‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hx

  simp [
    Normalized,
    normalize,
    hx,
    norm_smul,
    Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg x),
    hnorm
  ]

/--
Normalization does nothing to a vector that is already normalized.
-/
theorem normalize_eq_self_of_normalized
    (x : H384)
    (hx : Normalized x) :
    normalize x = x := by

  have hnorm :
      ‖x‖ = 1 :=
    hx

  have hx0 :
      x ≠ 0 := by
    intro hz
    subst x
    simp [Normalized] at hx

  simp [
    normalize,
    hx0,
    hnorm
  ]

/--
Normalization is idempotent on nonzero input.
-/
theorem normalize_idempotent_nonzero
    (x : H384)
    (hx : x ≠ 0) :
    normalize (normalize x) = normalize x := by
  apply normalize_eq_self_of_normalized
  exact normalize_nonzero_has_norm_one x hx

end ALLIS.H384Candidate
