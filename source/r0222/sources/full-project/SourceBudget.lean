import Lean

/-! Abstract source-group failure budget. The cost monotonicity and
actual fault bound are premises, not verified properties of real sources. -/
namespace ALLIS.Q9H

theorem mismatch_budget_coverage {G : Type}
    (cost : (G → Prop) → Nat) (mismatch failed : G → Prop) (budget : Nat)
    (mono : ∀ a b : G → Prop, (∀ g, a g → b g) → cost a ≤ cost b)
    (contained : ∀ g, mismatch g → failed g)
    (bounded : cost failed ≤ budget) : cost mismatch ≤ budget := by
  exact Nat.le_trans (mono mismatch failed contained) bounded

theorem ambiguity_persists_with_budget {W : Type}
    (cost : W → Nat) (claim : W → Prop) (small large : Nat)
    (ordered : small ≤ large)
    (yes : ∃ w, cost w ≤ small ∧ claim w)
    (no : ∃ w, cost w ≤ small ∧ ¬ claim w) :
    (∃ w, cost w ≤ large ∧ claim w) ∧
    (∃ w, cost w ≤ large ∧ ¬ claim w) := by
  obtain ⟨y, hy, cy⟩ := yes
  obtain ⟨n, hn, cn⟩ := no
  exact ⟨⟨y, Nat.le_trans hy ordered, cy⟩, ⟨n, Nat.le_trans hn ordered, cn⟩⟩

end ALLIS.Q9H
#print axioms ALLIS.Q9H.mismatch_budget_coverage
#print axioms ALLIS.Q9H.ambiguity_persists_with_budget
