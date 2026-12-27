import ALLIS

namespace ALLIS.IntegratedQualification

/-- Abstract controller admission conditions, not a refinement proof of Python,
    SQLite, Docker, cryptographic operations, or real-world identity. -/
structure Gates where
  d1 : Bool
  d2 : Bool
  d3 : Bool
  d4 : Bool
  current : Bool
  unused : Bool

def permit (g : Gates) : Prop :=
  g.d1 = true ∧ g.d2 = true ∧ g.d3 = true ∧ g.d4 = true ∧
  g.current = true ∧ g.unused = true

theorem all_gates_required (g : Gates) (h : permit g) :
    g.d1 = true ∧ g.d2 = true ∧ g.d3 = true ∧ g.d4 = true :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem revoked_denied (g : Gates) (h : g.current = false) : ¬ permit g := by
  intro p
  have hc := p.2.2.2.2.1
  rw [h] at hc
  cases hc

def burnUse (g : Gates) : Gates := { g with unused := false }

theorem claimed_denied (g : Gates) : ¬ permit (burnUse g) := by
  intro p
  have hu := p.2.2.2.2.2
  change false = true at hu
  cases hu

/-- This qualification plan has no production activation transition. -/
def productionActivation (_ : Gates) : Bool := false

theorem qualification_not_production (g : Gates) : productionActivation g = false := rfl

#print axioms all_gates_required
#print axioms revoked_denied
#print axioms claimed_denied
#print axioms qualification_not_production
end ALLIS.IntegratedQualification
