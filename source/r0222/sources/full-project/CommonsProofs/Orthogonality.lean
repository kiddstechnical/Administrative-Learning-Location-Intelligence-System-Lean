import CommonsProofs.HCommons
import Mathlib.Data.Finset.Basic

namespace ALLIS.Commons

/-!
Copyright (c) 2026.

This file provides a first orthogonality scaffold for the commons contribution space.
It defines disjoint support over a finite index set and states the expected theorem that
the inner construction vanishes when the supports are pointwise disjoint on that set.

For now, this theorem remains an admitted placeholder so that the overall Lean scaffold
can compile while the stronger formal argument is completed incrementally.
-/

def disjointSupport (x y : Contribution) (S : Finset Dim) : Prop :=
  ∀ d, d ∈ S → x d = 0 ∨ y d = 0

lemma inner_eq_zero_of_disjointSupport
    (x y : Contribution) (S : Finset Dim)
    (h : disjointSupport x y S) :
    Inner x y S = 0 := by
  have hlist : ∀ l : List Dim,
      (∀ d ∈ l, d ∈ S) →
      (l.map (fun d => x d * y d)).sum = 0 := by
    intro l
    induction l with
    | nil =>
        intro _
        simp
    | cons d ds ih =>
        intro hl
        have hd : d ∈ S := hl d (by simp)
        have hds : ∀ e ∈ ds, e ∈ S := by
          intro e he
          exact hl e (by simp [he])
        rcases h d hd with hx | hy
        · simp [hx, ih hds]
        · simp [hy, ih hds]
  unfold Inner
  apply hlist S.toList
  intro d hd
  exact Finset.mem_toList.mp hd

end ALLIS.Commons
