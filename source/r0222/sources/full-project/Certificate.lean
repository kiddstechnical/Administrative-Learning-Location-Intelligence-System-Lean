import Executable

/-! Q6F: exact integer prefix truncation certificates for explicitly supplied
factor terms. No dense expansion; no claim of arbitrary tensor compression.
Masses are recomputed from the supplied factors, not trusted caller scalars. -/
namespace ALLIS.Q6F
open ALLIS.Q6E

def vectorMass : ALLIS.Q6E.Vector → Int
  | [] => 0
  | x :: xs => |x| + vectorMass xs

def termMass : Term → Int
  | [] => 1
  | x :: xs => vectorMass x * termMass xs

def stateMass : List Term → Int
  | [] => 0
  | x :: xs => termMass x + stateMass xs

theorem vectorMass_nonneg (x : ALLIS.Q6E.Vector) : 0 ≤ vectorMass x := by
  induction x with
  | nil => decide
  | cons a x ih => exact add_nonneg (abs_nonneg a) ih

theorem termMass_nonneg (x : Term) : 0 ≤ termMass x := by
  induction x with
  | nil => decide
  | cons a x ih => exact mul_nonneg (vectorMass_nonneg a) ih

theorem stateMass_nonneg (x : List Term) : 0 ≤ stateMass x := by
  induction x with
  | nil => decide
  | cons a x ih => exact add_nonneg (termMass_nonneg a) ih

theorem dot_mass_bound (x y : ALLIS.Q6E.Vector) :
    |(dotLoop (x.zip y)).1| ≤ vectorMass x * vectorMass y := by
  induction x generalizing y with
  | nil => simp [dotLoop, vectorMass]
  | cons a x ih =>
    cases y with
    | nil => simp [dotLoop, vectorMass]
    | cons b y =>
      change |a * b + (dotLoop (x.zip y)).1| ≤
        (|a| + vectorMass x) * (|b| + vectorMass y)
      calc
        _ ≤ |a * b| + |(dotLoop (x.zip y)).1| := abs_add_le _ _
        _ ≤ |a * b| + vectorMass x * vectorMass y := add_le_add (le_refl _) (ih y)
        _ ≤ _ := by
          rw [abs_mul]
          nlinarith [mul_nonneg (abs_nonneg a) (vectorMass_nonneg y),
            mul_nonneg (vectorMass_nonneg x) (abs_nonneg b)]

def pairScore (x y : Term) : Int := (pairLoop (pairInputs x y)).1

-- This bound assumes equal numbers of domains. Unchecked zip truncation
-- would otherwise discard factors of mass zero and invalidate the bound.
theorem pair_mass_bound (x y : Term) (h : x.length = y.length) :
    |pairScore x y| ≤ termMass x * termMass y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => decide
    | cons b y => simp at h
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      have hl : x.length = y.length := by simpa using h
      change |(dotLoop (a.zip b)).1 * pairScore x y| ≤
        (vectorMass a * termMass x) * (vectorMass b * termMass y)
      rw [abs_mul]
      calc
        _ ≤ (vectorMass a * vectorMass b) * (termMass x * termMass y) :=
          mul_le_mul (dot_mass_bound a b) (ih y hl) (abs_nonneg _)
            (mul_nonneg (vectorMass_nonneg a) (vectorMass_nonneg b))
        _ = _ := by ring

def scoreAgainst (x : Term) : List Term → Int
  | [] => 0
  | y :: ys => pairScore x y + scoreAgainst x ys

def score (f : List Term) (g : List Term) : Int :=
  match f with
  | [] => 0
  | x :: xs => scoreAgainst x g + score xs g

theorem scoreAgainst_bound (x : Term) (g : List Term)
    (h : ∀ y ∈ g, x.length = y.length) :
    |scoreAgainst x g| ≤ termMass x * stateMass g := by
  induction g with
  | nil => simp [scoreAgainst, stateMass]
  | cons y ys ih =>
    have hy := h y (by simp)
    have ht : ∀ z ∈ ys, x.length = z.length := by
      intro z hz
      exact h z (by simp [hz])
    change |pairScore x y + scoreAgainst x ys| ≤
      termMass x * (termMass y + stateMass ys)
    calc
      _ ≤ |pairScore x y| + |scoreAgainst x ys| := abs_add_le _ _
      _ ≤ termMass x * termMass y + termMass x * stateMass ys :=
        add_le_add (pair_mass_bound x y hy) (ih ht)
      _ = _ := by ring

theorem score_bound (f g : List Term)
    (h : ∀ x ∈ f, ∀ y ∈ g, x.length = y.length) :
    |score f g| ≤ stateMass f * stateMass g := by
  induction f with
  | nil => simp [score, stateMass]
  | cons x xs ih =>
    have hx : ∀ y ∈ g, x.length = y.length := h x (by simp)
    have ht : ∀ a ∈ xs, ∀ y ∈ g, a.length = y.length := by
      intro a ha
      exact h a (by simp [ha])
    change |scoreAgainst x g + score xs g| ≤
      (termMass x + stateMass xs) * stateMass g
    calc
      _ ≤ |scoreAgainst x g| + |score xs g| := abs_add_le _ _
      _ ≤ termMass x * stateMass g + stateMass xs * stateMass g :=
        add_le_add (scoreAgainst_bound x g hx) (ih ht)
      _ = _ := by ring

theorem score_append (kept omitted g : List Term) :
    score (kept ++ omitted) g = score kept g + score omitted g := by
  induction kept with
  | nil => simp [score]
  | cons x xs ih => simp [score, ih, add_assoc]

theorem rankLoop_append (a b : List (List Pairs)) :
    (rankLoop (a ++ b)).1 = (rankLoop a).1 + (rankLoop b).1 := by
  induction a with
  | nil => simp [rankLoop]
  | cons x xs ih => simp [rankLoop, ih, add_assoc]

theorem scoreAgainst_correspondence (x : Term) (g : List Term) :
    scoreAgainst x g = (rankLoop (g.map fun y => pairInputs x y)).1 := by
  induction g with
  | nil => rfl
  | cons y ys ih => simp [scoreAgainst, pairScore, rankLoop, ih]

theorem score_correspondence (f g : List Term) : score f g = (factorEval f g).1 := by
  induction f with
  | nil => rfl
  | cons x xs ih =>
    change scoreAgainst x g + score xs g =
      (rankLoop ((g.map fun y => pairInputs x y) ++ rankInputs xs g)).1
    simp only [rankLoop_append, scoreAgainst_correspondence, ih, factorEval]

def budget (omitted g : List Term) : Int := stateMass omitted * stateMass g

theorem budget_nonneg (omitted g : List Term) : 0 ≤ budget omitted g :=
  mul_nonneg (stateMass_nonneg omitted) (stateMass_nonneg g)

theorem prefix_error (kept omitted g : List Term)
    (h : ∀ x ∈ omitted, ∀ y ∈ g, x.length = y.length) :
    |score (kept ++ omitted) g - score kept g| ≤ budget omitted g := by
  rw [score_append]
  have he : score kept g + score omitted g - score kept g = score omitted g := by ring
  rw [he]
  exact score_bound omitted g h

-- Kept and omitted lists are an explicit partition of the reference input.
-- The theorem uses exact integers and a shape assumption, not a remote certificate.
def certifiedPrefix (authorized : Bool) (kept omitted g : List Term) (t : Int) : Bool × Bool :=
  if authorized then
    execute true (score kept g) (budget omitted g) t (fun _ => score (kept ++ omitted) g)
  else (false, false)

theorem certified_prefix_correct (authorized : Bool) (kept omitted g : List Term) (t : Int)
    (h : ∀ x ∈ omitted, ∀ y ∈ g, x.length = y.length) :
    (certifiedPrefix authorized kept omitted g t).1 = true ↔
      authorized = true ∧ t ≤ (factorEval (kept ++ omitted) g).1 := by
  have hb := abs_le.mp (prefix_error kept omitted g h)
  have hc : true = true → score kept g - budget omitted g ≤ score (kept ++ omitted) g ∧
      score (kept ++ omitted) g ≤ score kept g + budget omitted g := by
    intro _
    constructor <;> omega
  rw [← score_correspondence]
  cases authorized <;> simp [certifiedPrefix, execute_correct true (score kept g) (budget omitted g) t
    (fun _ => score (kept ++ omitted) g) hc]

end ALLIS.Q6F
