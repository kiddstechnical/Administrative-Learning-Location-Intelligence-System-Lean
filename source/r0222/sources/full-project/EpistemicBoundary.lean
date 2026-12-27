import Lean

/-!
Q9F candidate: finite evidence compatibility and conditional epistemic support.
This is not a model of authenticated observations, truth acquisition, or production
admission. The compatibility flags must be supplied by a separately qualified
observation process and must include the actual world for the soundness result.
-/
namespace ALLIS.Q9F

inductive Verdict where
  | withheld | support | refute | ambiguous | inconsistent
  deriving DecidableEq, Repr

def adjudicate (provenance permission possibleFalse possibleTrue : Bool) : Verdict :=
  if provenance && permission then
    match possibleFalse, possibleTrue with
    | false, true => .support
    | true, false => .refute
    | true, true => .ambiguous
    | false, false => .inconsistent
  else .withheld

def compatible (possibleFalse possibleTrue worldTruth : Bool) : Bool :=
  if worldTruth then possibleTrue else possibleFalse

-- The observation need not encode the complete world. A claim that differs
-- between two observationally equivalent worlds cannot be recovered in both.
theorem collision_no_exact_decoder {W E A : Type} (observe : W → E)
    (truth : W → A) (w₁ w₂ : W) (same : observe w₁ = observe w₂)
    (different : truth w₁ ≠ truth w₂) :
    ¬ ∃ f : E → A, ∀ w, f (observe w) = truth w := by
  intro h
  obtain ⟨f, hf⟩ := h
  apply different
  calc
    truth w₁ = f (observe w₁) := (hf w₁).symm
    _ = f (observe w₂) := congrArg f same
    _ = truth w₂ := hf w₂

theorem support_sound (p a f t w : Bool)
    (h : adjudicate p a f t = .support)
    (actual_included : compatible f t w = true) : w = true := by
  cases p <;> cases a <;> cases f <;> cases t <;> cases w <;>
    simp_all [adjudicate, compatible]

theorem refute_sound (p a f t w : Bool)
    (h : adjudicate p a f t = .refute)
    (actual_included : compatible f t w = true) : w = false := by
  cases p <;> cases a <;> cases f <;> cases t <;> cases w <;>
    simp_all [adjudicate, compatible]

theorem ambiguity_not_support (p a : Bool) :
    adjudicate p a true true ≠ .support := by
  cases p <;> cases a <;> simp [adjudicate]

theorem empty_not_support (p a : Bool) :
    adjudicate p a false false ≠ .support := by
  cases p <;> cases a <;> simp [adjudicate]

theorem denial_withheld (p a f t : Bool)
    (h : p = false ∨ a = false) : adjudicate p a f t = .withheld := by
  cases p <;> cases a <;> cases f <;> cases t <;> simp_all [adjudicate]

theorem support_requires_both (p a f t : Bool)
    (h : adjudicate p a f t = .support) : p = true ∧ a = true := by
  cases p <;> cases a <;> cases f <;> cases t <;> simp_all [adjudicate]

def verdictCode : Verdict → Nat
  | .withheld => 0
  | .support => 1
  | .refute => 2
  | .ambiguous => 3
  | .inconsistent => 4

end ALLIS.Q9F

#print axioms ALLIS.Q9F.collision_no_exact_decoder
#print axioms ALLIS.Q9F.support_sound
#print axioms ALLIS.Q9F.refute_sound
#print axioms ALLIS.Q9F.ambiguity_not_support
#print axioms ALLIS.Q9F.empty_not_support
#print axioms ALLIS.Q9F.denial_withheld
#print axioms ALLIS.Q9F.support_requires_both

-- Enumerate the same finite decision table as the independent Python model.
#eval ([false, true].flatMap fun p => [false, true].flatMap fun a =>
  [false, true].flatMap fun f => [false, true].map fun t =>
    (ALLIS.Q9F.verdictCode (ALLIS.Q9F.adjudicate p a f t)))
