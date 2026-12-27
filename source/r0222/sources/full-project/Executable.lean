import EndToEnd

/-! Q6E: executable integer arithmetic and certificate-driven control flow.
The counted operations are arithmetic only; input pairing, validation,
allocation, integer bit complexity and certificate construction are not free.
The pure reference and IO version have the same written branching structure;
this is not a proof of compiler or IO refinement. -/
namespace ALLIS.Q6E

abbrev Vector := List Int
abbrev Term := List Vector
abbrev Pairs := List (Int × Int)

-- Recursion uses a zero seed, with one multiply and one add per pair.
def dotLoop : Pairs → Int × Nat
  | [] => (0, 0)
  | p :: ps =>
    let acc := dotLoop ps
    (p.1 * p.2 + acc.1, acc.2 + 2)

def dotValue (ps : Pairs) : Int := (ps.map fun p => p.1 * p.2).sum

theorem dotLoop_value (ps : Pairs) : (dotLoop ps).1 = dotValue ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [dotLoop, dotValue, ih]

theorem dotLoop_cost (ps : Pairs) : (dotLoop ps).2 = ps.length * 2 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [dotLoop, ih, Nat.add_mul]

-- One multiplication per domain after evaluating its dot product.
def pairLoop : List Pairs → Int × Nat
  | [] => (1, 0)
  | p :: ps =>
    let a := dotLoop p
    let b := pairLoop ps
    (a.1 * b.1, a.2 + b.2 + 1)

theorem pairLoop_value (ps : List Pairs) :
    (pairLoop ps).1 = (ps.map dotValue).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [pairLoop, dotLoop_value, ih]

theorem pairLoop_cost (ps : List Pairs) (d : Nat)
    (h : ∀ p ∈ ps, p.length = d) : (pairLoop ps).2 = ps.length * (d * 2 + 1) := by
  induction ps with
  | nil => simp [pairLoop]
  | cons p ps ih =>
    have hp : p.length = d := h p (by simp)
    have ht : ∀ q ∈ ps, q.length = d := by
      intro q hq
      exact h q (by simp [hq])
    simp only [pairLoop, dotLoop_cost, hp, ih ht, List.length_cons, Nat.add_mul,
      Nat.one_mul] <;> omega

-- One addition per rank-pair contribution.
def rankLoop : List (List Pairs) → Int × Nat
  | [] => (0, 0)
  | p :: ps =>
    let a := pairLoop p
    let b := rankLoop ps
    (a.1 + b.1, a.2 + b.2 + 1)

theorem rankLoop_value (ps : List (List Pairs)) :
    (rankLoop ps).1 = (ps.map fun p => (p.map dotValue).prod).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [rankLoop, pairLoop_value, ih]

theorem rankLoop_cost (ps : List (List Pairs)) (n d : Nat)
    (h : ∀ p ∈ ps, p.length = n ∧ ∀ q ∈ p, q.length = d) :
    (rankLoop ps).2 = ps.length * (n * (d * 2 + 1) + 1) := by
  induction ps with
  | nil => simp [rankLoop]
  | cons p ps ih =>
    have hp := h p (by simp)
    have ht : ∀ a ∈ ps, a.length = n ∧ ∀ q ∈ a, q.length = d := by
      intro a ha
      exact h a (by simp [ha])
    simp only [rankLoop, pairLoop_cost p d hp.2, hp.1, ih ht, List.length_cons,
      Nat.add_mul, Nat.one_mul] <;> omega

theorem rank_cost_model (ps : List (List Pairs)) (n d r s : Nat)
    (hlen : ps.length = r * s)
    (h : ∀ p ∈ ps, p.length = n ∧ ∀ q ∈ p, q.length = d) :
    (rankLoop ps).2 = ALLIS.Q6B.factorCost n d r s := by
  rw [rankLoop_cost ps n d h, hlen, ALLIS.Q6B.factorCost_formula]

theorem dense_cost_model (ps : Pairs) (n d : Nat) (h : ps.length = d ^ n) :
    (dotLoop ps).2 = ALLIS.Q6B.denseCost n d := by
  rw [dotLoop_cost, h, ALLIS.Q6B.denseCost_formula]

-- Raw pairing truncates unequal lists. The caller must validate shapes.
-- The proofs above are for well-shaped paired inputs, not arbitrary tensors.
def pairInputs (f g : Term) : List Pairs :=
  (f.zip g).map fun p => p.1.zip p.2

def rankInputs (f g : List Term) : List (List Pairs) :=
  f.flatMap fun a => g.map fun b => pairInputs a b

def factorEval (f g : List Term) : Int × Nat := rankLoop (rankInputs f g)

def shapeOK (n d : Nat) (f : List Term) : Bool :=
  f.all fun t => decide (t.length = n) && t.all (fun v => decide (v.length = d))

def factorEvalChecked (n d : Nat) (f g : List Term) : Option (Int × Nat) :=
  if shapeOK n d f && shapeOK n d g then some (factorEval f g) else none

theorem malformed_shape_rejected (n d : Nat) (f g : List Term)
    (h : shapeOK n d f = false) : factorEvalChecked n d f g = none := by
  simp [factorEvalChecked, h]

-- Integer comparisons are executable. No floating-point error is hidden.
def intChoice (available : Bool) (approxScore ε threshold : Int) : Option Bool :=
  if available = true ∧ 0 ≤ ε then
    if threshold ≤ approxScore - ε then some true
    else if approxScore + ε < threshold then some false else none
  else none

theorem integer_choice_agrees (available : Bool) (a ε t : Int) :
    intChoice available a ε t = ALLIS.Q6D.certifiedChoice available (a : ℝ) (ε : ℝ) (t : ℝ) := by
  have h0 : ((0 : ℝ) ≤ (ε : ℝ)) ↔ (0 : Int) ≤ ε := by norm_cast
  have h1 : ((t : ℝ) ≤ (a : ℝ) - (ε : ℝ)) ↔ t ≤ a - ε := by norm_cast
  have h2 : ((a : ℝ) + (ε : ℝ) < (t : ℝ)) ↔ a + ε < t := by norm_cast
  simp [intChoice, ALLIS.Q6D.certifiedChoice, h0, h1, h2]

-- The second component records whether the reference branch was selected.
-- The exact reference is supplied as a thunk, not as an eager score.
def execute (available : Bool) (a ε t : Int) (reference : Unit → Int) : Bool × Bool :=
  match intChoice available a ε t with
  | some b => (b, false)
  | none => (decide (t ≤ reference ()), true)

theorem certified_no_fallback (available : Bool) (a ε t : Int) (reference : Unit → Int)
    (b : Bool) (h : intChoice available a ε t = some b) :
    execute available a ε t reference = (b, false) := by
  simp [execute, h]

theorem missing_uses_fallback (a ε t : Int) (reference : Unit → Int) :
    execute false a ε t reference = (decide (t ≤ reference ()), true) := by
  simp [execute, intChoice]

theorem execute_correct (available : Bool) (a ε t : Int) (reference : Unit → Int)
    (hcert : available = true → a - ε ≤ reference () ∧ reference () ≤ a + ε) :
    (execute available a ε t reference).1 = true ↔ t ≤ reference () := by
  by_cases hc : available = true ∧ 0 ≤ ε
  · by_cases ha : t ≤ a - ε
    · have h := le_trans ha (hcert hc.1).1
      simp [execute, intChoice, hc, ha, h]
    · by_cases hr : a + ε < t
      · have h := not_le.mpr (lt_of_le_of_lt (hcert hc.1).2 hr)
        simp [execute, intChoice, hc, ha, hr, h]
      · simp [execute, intChoice, hc, ha, hr]
  · simp [execute, intChoice, hc]

def governedExecute (authorized available : Bool) (a ε t : Int)
    (reference : Unit → Int) : Bool × Bool :=
  if authorized then execute available a ε t reference else (false, false)

theorem unauthorized_no_reference (available : Bool) (a ε t : Int) (reference : Unit → Int) :
    governedExecute false available a ε t reference = (false, false) := by rfl

theorem governed_correct (authorized available : Bool) (a ε t : Int) (reference : Unit → Int)
    (hcert : available = true → a - ε ≤ reference () ∧ reference () ≤ a + ε) :
    (governedExecute authorized available a ε t reference).1 = true ↔
      authorized = true ∧ t ≤ reference () := by
  cases authorized <;> simp [governedExecute, execute_correct available a ε t reference hcert]

-- Operational positive and negative controls use an actual IO callback.
def executeIO (authorized available : Bool) (a ε t : Int) (reference : IO Int) : IO (Bool × Bool) :=
  if authorized then
    match intChoice available a ε t with
    | some b => pure (b, false)
    | none => do
      let v ← reference
      pure (decide (t ≤ v), true)
  else pure (false, false)

end ALLIS.Q6E
