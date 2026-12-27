import Certificate

/-! Q6G: prepared immutable masses and residual-only fallback. Proof fields
bind cached masses to the supplied lists. No claim of cache authenticity across
processes or of inexpensive shape validation. -/
namespace ALLIS.Q6G
open ALLIS.Q6E ALLIS.Q6F

structure PreparedPrefix where
  kept : List Term
  omitted : List Term
  mass : Int
  mass_ok : mass = stateMass omitted

structure PreparedQuery where
  terms : List Term
  mass : Int
  mass_ok : mass = stateMass terms

def preparePrefix (kept omitted : List Term) : PreparedPrefix :=
  ⟨kept, omitted, stateMass omitted, rfl⟩

def prepareQuery (g : List Term) : PreparedQuery :=
  ⟨g, stateMass g, rfl⟩

def cachedBudget (p : PreparedPrefix) (q : PreparedQuery) : Int := p.mass * q.mass

theorem cached_budget_eq (p : PreparedPrefix) (q : PreparedQuery) :
    cachedBudget p q = budget p.omitted q.terms := by
  simp [cachedBudget, budget, p.mass_ok, q.mass_ok]

theorem cached_budget_nonneg (p : PreparedPrefix) (q : PreparedQuery) :
    0 ≤ cachedBudget p q := by
  rw [cached_budget_eq]
  exact budget_nonneg _ _

theorem cached_error (p : PreparedPrefix) (q : PreparedQuery)
    (h : ∀ x ∈ p.omitted, ∀ y ∈ q.terms, x.length = y.length) :
    |score (p.kept ++ p.omitted) q.terms - score p.kept q.terms| ≤ cachedBudget p q := by
  rw [cached_budget_eq]
  exact prefix_error _ _ _ h

def residualReference (p : PreparedPrefix) (q : PreparedQuery) (a : Int) : Int :=
  a + score p.omitted q.terms

theorem residual_reference_exact (p : PreparedPrefix) (q : PreparedQuery) :
    residualReference p q (score p.kept q.terms) = score (p.kept ++ p.omitted) q.terms := by
  rw [residualReference, score_append]

def cachedDecision (authorized : Bool) (p : PreparedPrefix) (q : PreparedQuery) (t : Int) : Bool × Bool :=
  if authorized then
    let a := score p.kept q.terms
    execute true a (cachedBudget p q) t (fun _ => residualReference p q a)
  else (false, false)

theorem cached_decision_eq (authorized : Bool) (p : PreparedPrefix) (q : PreparedQuery) (t : Int) :
    cachedDecision authorized p q t = certifiedPrefix authorized p.kept p.omitted q.terms t := by
  simp [cachedDecision, certifiedPrefix, cached_budget_eq, residualReference, score_append]

theorem cached_decision_correct (authorized : Bool) (p : PreparedPrefix) (q : PreparedQuery) (t : Int)
    (h : ∀ x ∈ p.omitted, ∀ y ∈ q.terms, x.length = y.length) :
    (cachedDecision authorized p q t).1 = true ↔
      authorized = true ∧ t ≤ (factorEval (p.kept ++ p.omitted) q.terms).1 := by
  rw [cached_decision_eq]
  exact certified_prefix_correct authorized p.kept p.omitted q.terms t h

theorem unauthorized_cached (p : PreparedPrefix) (q : PreparedQuery) (t : Int) :
    cachedDecision false p q t = (false, false) := by rfl

-- Additive unit-count model: one multiply for the cached budget per query,
-- plus one add for combining the prefix and residual in each fallback.
-- Setup includes every charged cache construction; a constant per-query
-- prefix cost K and full score cost K+T; F queries require fallback.
def cachedWork (S Q F K T : Nat) : Nat := S + Q * (K + 1) + F * (T + 1)
def fullWork (Q K T : Nat) : Nat := Q * (K + T)

theorem cached_break_even (S Q F K T : Nat) :
    cachedWork S Q F K T < fullWork Q K T ↔ S + Q + F * (T + 1) < Q * T := by
  simp only [cachedWork, fullWork, Nat.mul_add, Nat.mul_one]
  omega

theorem all_fallback_no_saving (S Q K T : Nat) :
    fullWork Q K T ≤ cachedWork S Q Q K T := by
  simp only [cachedWork, fullWork, Nat.mul_add, Nat.mul_one]
  omega

end ALLIS.Q6G
