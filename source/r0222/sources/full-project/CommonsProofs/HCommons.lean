import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Basic

namespace ALLIS.Commons

/-!
Copyright (c) 2026.

This file provides a minimal formal scaffold for a commons-style contribution space.
It introduces abstract user and dimension indices, finite-support contribution vectors,
a sovereign partition record, and simple aggregate and inner constructions.

The purpose of this module is to supply a stable Lean foundation for later formal work
on commons aggregation, orthogonality, and noninvertibility, while keeping the present
runtime implementation and the future proof obligations clearly separated.
-/

abbrev UserId := Nat
abbrev Dim := Nat
abbrev Contribution := Dim → ℝ

def supportFinite (v : Contribution) : Prop :=
  ∃ S : Finset Dim, ∀ d, d ∉ S → v d = 0

structure SovereignPartition where
  user : UserId
  vec : Contribution
  finite_support : supportFinite vec

noncomputable def Aggregate (parts : Finset SovereignPartition) : Contribution :=
  fun d => (parts.toList.map (fun p => p.vec d)).sum

noncomputable def Inner (x y : Contribution) (S : Finset Dim) : ℝ :=
  (S.toList.map (fun d => x d * y d)).sum

lemma inner_symm (x y : Contribution) (S : Finset Dim) :
    Inner x y S = Inner y x S := by
  unfold Inner
  congr
  funext d
  exact mul_comm (x d) (y d)

lemma inner_nonneg (x : Contribution) (S : Finset Dim) :
    0 ≤ Inner x x S := by
  have hlist : ∀ l : List Dim,
      0 ≤ (l.map (fun d => x d * x d)).sum := by
    intro l
    induction l with
    | nil =>
        simp
    | cons d ds ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_nonneg (mul_self_nonneg (x d)) ih
  unfold Inner
  exact hlist S.toList

end ALLIS.Commons
