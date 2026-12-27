import Lean

/-! Q9G: endpoint characterization of a monotone binary query on an
interval of independently optional facts. The relation is abstract;
the hypotheses include the endpoint witnesses and monotonicity.
No assertion is made here about actual-world observation or Python correspondence. -/
namespace ALLIS.Q9G

theorem possible_true_iff_upper {W : Type} (le : W → W → Prop)
    (reach : W → Prop) (lo hi : W)
    (lo_hi : le lo hi) (hi_hi : le hi hi)
    (mono : ∀ x y, le x y → reach x → reach y) :
    (∃ w, le lo w ∧ le w hi ∧ reach w) ↔ reach hi := by
  constructor
  · intro h
    obtain ⟨w, _, wh, rw⟩ := h
    exact mono w hi wh rw
  · intro h
    exact ⟨hi, lo_hi, hi_hi, h⟩

theorem possible_false_iff_not_lower {W : Type} (le : W → W → Prop)
    (reach : W → Prop) (lo hi : W)
    (lo_lo : le lo lo) (lo_hi : le lo hi)
    (mono : ∀ x y, le x y → reach x → reach y) :
    (∃ w, le lo w ∧ le w hi ∧ ¬ reach w) ↔ ¬ reach lo := by
  constructor
  · intro h rlo
    obtain ⟨w, lw, _, nrw⟩ := h
    exact nrw (mono lo w lw rlo)
  · intro h
    exact ⟨lo, lo_lo, lo_hi, h⟩

theorem interval_cannot_reverse {W : Type} (le : W → W → Prop)
    (reach : W → Prop) (lo hi : W) (lo_hi : le lo hi)
    (mono : ∀ x y, le x y → reach x → reach y) :
    ¬ (reach lo ∧ ¬ reach hi) := by
  intro h
  exact h.2 (mono lo hi lo_hi h.1)

end ALLIS.Q9G

#print axioms ALLIS.Q9G.possible_true_iff_upper
#print axioms ALLIS.Q9G.possible_false_iff_not_lower
#print axioms ALLIS.Q9G.interval_cannot_reverse
