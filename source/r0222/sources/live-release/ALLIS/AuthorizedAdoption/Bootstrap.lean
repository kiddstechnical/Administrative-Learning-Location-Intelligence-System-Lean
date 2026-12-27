/-
ALLIS Lean bootstrap.

This file qualifies the Lean environment only.
It does not formalize or promote any Step-12 theorem.
-/

namespace ALLIS.AuthorizedAdoption

theorem lean_bootstrap_arithmetic : 2 + 2 = 4 := by
  decide

theorem lean_bootstrap_implication
    (p q : Prop)
    (hp : p)
    (hpq : p → q) :
    q := by
  exact hpq hp

end ALLIS.AuthorizedAdoption
