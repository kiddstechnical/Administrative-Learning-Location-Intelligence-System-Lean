import ALLISR16C

/-! R16D: conditional threshold cognition. Exact real completions, no
finite-precision bridge, source-truth assumption or new operational authority.
Q9F flags are derived from the completion set, not supplied by a score producer.
Review is a prospective specialization of the existing dual-cortex rejoin.
Left = meaning and right = analysis is a local modeling choice. -/
namespace ALLIS.R16D
open ALLIS.R16B ALLIS.R16C
open ALLIS.Computational.CognitiveComposition
open ALLIS.Computational.DualCortex
open ALLIS.ProductionClosure
open scoped BigOperators
noncomputable section

structure ScoreClaim (ι : Type) where
  observations : PartialState ι
  weights : ι → ℝ
  threshold : ℝ

def holds {ι : Type} [Fintype ι] (q : ScoreClaim ι) (x : ι → ℝ) : Prop :=
  q.threshold ≤ realScore x q.weights

def possibleTrue {ι : Type} [Fintype ι] (q : ScoreClaim ι) : Bool := by
  classical
  exact decide (∃ x : ι → ℝ, Completion q.observations x ∧ holds q x)

def possibleFalse {ι : Type} [Fintype ι] (q : ScoreClaim ι) : Bool := by
  classical
  exact decide (∃ x : ι → ℝ, Completion q.observations x ∧ ¬ holds q x)

private theorem true_iff {ι : Type} [Fintype ι] (q : ScoreClaim ι) :
    possibleTrue q = true ↔ ∃ x : ι → ℝ, Completion q.observations x ∧ holds q x := by
  classical
  simp [possibleTrue]

private theorem false_iff {ι : Type} [Fintype ι] (q : ScoreClaim ι) :
    possibleFalse q = true ↔ ∃ x : ι → ℝ, Completion q.observations x ∧ ¬ holds q x := by
  classical
  simp [possibleFalse]

-- Pure mathematical analysis, not an authority or disclosure decision.
def scoreVerdict {ι : Type} [Fintype ι] (q : ScoreClaim ι) : ALLIS.Q9F.Verdict :=
  ALLIS.Q9F.adjudicate true true (possibleFalse q) (possibleTrue q)

theorem score_reaches_every_value {ι : Type} [Fintype ι]
    (s : PartialState ι) (c : ι → ℝ) (i : ι) (hi : s i = none)
    (hc : c i ≠ 0) (target : ℝ) :
    ∃ y : ι → ℝ, Completion s y ∧ realScore y c = target := by
  classical
  let x := fillZero s
  let d := (target - realScore x c) / c i
  let y : ι → ℝ := fun j => if j = i then x j + d else x j
  have hx : Completion s x := fillZero_is_completion s
  have hy : Completion s y := by
    intro j v hj
    by_cases hji : j = i
    · subst j
      rw [hi] at hj
      simp at hj
    · simpa [y, hji] using hx j v hj
  have hdiff : realScore y c - realScore x c = d * c i := by
    unfold realScore
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp [y] <;> ring
    · intro j _ hj
      simp [y, hj]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  have hd : d * c i = target - realScore x c := by
    dsimp [d]
    field_simp [hc] <;> ring
  refine ⟨y, hy, ?_⟩
  linarith

theorem active_missing_ambiguous {ι : Type} [Fintype ι] (q : ScoreClaim ι)
    (i : ι) (hi : q.observations i = none) (hc : q.weights i ≠ 0) :
    scoreVerdict q = .ambiguous := by
  obtain ⟨x, hx, hs⟩ := score_reaches_every_value q.observations q.weights i hi hc q.threshold
  obtain ⟨y, hy, ht⟩ := score_reaches_every_value q.observations q.weights i hi hc (q.threshold - 1)
  have hp : possibleTrue q = true := (true_iff q).mpr ⟨x, hx, by
    simp [holds, hs]⟩
  have hn : possibleFalse q = true := (false_iff q).mpr ⟨y, hy, by
    unfold holds
    rw [ht]
    linarith⟩
  simp [scoreVerdict, hp, hn, ALLIS.Q9F.adjudicate]

theorem determined_score_verdict {ι : Type} [Fintype ι] (q : ScoreClaim ι)
    (hz : ∀ i, q.observations i = none → q.weights i = 0) :
    (holds q (fillZero q.observations) → scoreVerdict q = .support) ∧
    (¬ holds q (fillZero q.observations) → scoreVerdict q = .refute) := by
  have hx := fillZero_is_completion q.observations
  have same : ∀ y : ι → ℝ, Completion q.observations y →
      realScore y q.weights = realScore (fillZero q.observations) q.weights := by
    intro y hy
    exact score_agrees_when_missing_zero _ _ _ _ hy hx hz
  constructor
  · intro h
    have ht : possibleTrue q = true := (true_iff q).mpr ⟨_, hx, h⟩
    have hf : possibleFalse q = false := by
      cases he : possibleFalse q with
      | false => rfl
      | true =>
        obtain ⟨y, hy, hn⟩ := (false_iff q).mp he
        apply False.elim
        apply hn
        unfold holds at h ⊢
        rw [same y hy]
        exact h
    simp [scoreVerdict, ht, hf, ALLIS.Q9F.adjudicate]
  · intro h
    have hf : possibleFalse q = true := (false_iff q).mpr ⟨_, hx, h⟩
    have ht : possibleTrue q = false := by
      cases he : possibleTrue q with
      | false => rfl
      | true =>
        obtain ⟨y, hy, hp⟩ := (true_iff q).mp he
        apply False.elim
        apply h
        unfold holds at hp ⊢
        rw [same y hy] at hp
        exact hp
    simp [scoreVerdict, ht, hf, ALLIS.Q9F.adjudicate]

theorem score_support_sound {ι : Type} [Fintype ι] (q : ScoreClaim ι) (x : ι → ℝ)
    (hx : Completion q.observations x) (h : scoreVerdict q = .support) : holds q x := by
  by_contra hn
  have hf := (false_iff q).mpr ⟨x, hx, hn⟩
  have bad := ALLIS.Q9F.support_sound true true (possibleFalse q) (possibleTrue q) false h
    (by simp [ALLIS.Q9F.compatible, hf])
  simp at bad

theorem score_refute_sound {ι : Type} [Fintype ι] (q : ScoreClaim ι) (x : ι → ℝ)
    (hx : Completion q.observations x) (h : scoreVerdict q = .refute) : ¬ holds q x := by
  intro hp
  have ht := (true_iff q).mpr ⟨x, hx, hp⟩
  have bad := ALLIS.Q9F.refute_sound true true (possibleFalse q) (possibleTrue q) true h
    (by simp [ALLIS.Q9F.compatible, ht])
  simp at bad

inductive Review where
  | conflict
  | result (verdict : ALLIS.Q9F.Verdict)
  deriving DecidableEq, Repr

def align (meaning : Bool) (verdict : ALLIS.Q9F.Verdict) : Review :=
  match verdict with
  | .support => if meaning then .result .support else .conflict
  | .refute => if meaning then .conflict else .result .refute
  | v => .result v

abbrev Meaning (ι : Type) := ScoreClaim ι × Bool

-- A standalone review accepts a Joined value; its authority is not established
-- by the value alone. The intended entry below calls the original rejoin gate.
def review {ι : Type} [Fintype ι] (j : Option (Joined (Meaning ι) (ScoreClaim ι))) : Review := by
  classical
  exact match j with
  | none => .result .withheld
  | some v =>
    if v.outputs.left.value.1 = v.outputs.right.value then
      align v.outputs.left.value.2 (scoreVerdict v.outputs.right.value)
    else .conflict

theorem review_mismatched_claim_conflict {ι : Type} [Fintype ι]
    (j : Joined (Meaning ι) (ScoreClaim ι))
    (h : j.outputs.left.value.1 ≠ j.outputs.right.value) :
    review (some j) = .conflict := by
  classical
  simp [review, h]

theorem review_active_missing_ambiguous {ι : Type} [Fintype ι]
    (j : Joined (Meaning ι) (ScoreClaim ι))
    (he : j.outputs.left.value.1 = j.outputs.right.value)
    (i : ι) (hi : j.outputs.right.value.observations i = none)
    (hc : j.outputs.right.value.weights i ≠ 0) :
    review (some j) = .result .ambiguous := by
  classical
  have hv := active_missing_ambiguous j.outputs.right.value i hi hc
  simp [review, he, hv, align]

theorem review_support_sound {ι : Type} [Fintype ι] (j : Joined (Meaning ι) (ScoreClaim ι))
    (x : ι → ℝ) (hx : Completion j.outputs.right.value.observations x)
    (h : review (some j) = .result .support) :
    j.outputs.left.value.1 = j.outputs.right.value ∧
      j.outputs.left.value.2 = true ∧ holds j.outputs.right.value x := by
  classical
  by_cases he : j.outputs.left.value.1 = j.outputs.right.value
  · have ha : align j.outputs.left.value.2 (scoreVerdict j.outputs.right.value) = .result .support := by
      simpa [review, he] using h
    have hb : j.outputs.left.value.2 = true ∧ scoreVerdict j.outputs.right.value = .support := by
      cases hm : j.outputs.left.value.2 <;> cases hv : scoreVerdict j.outputs.right.value <;>
        simp [align, hm, hv] at ha ⊢
    exact ⟨he, hb.1, score_support_sound _ x hx hb.2⟩
  · simp [review, he] at h

theorem review_refute_sound {ι : Type} [Fintype ι] (j : Joined (Meaning ι) (ScoreClaim ι))
    (x : ι → ℝ) (hx : Completion j.outputs.right.value.observations x)
    (h : review (some j) = .result .refute) :
    j.outputs.left.value.1 = j.outputs.right.value ∧
      j.outputs.left.value.2 = false ∧ ¬ holds j.outputs.right.value x := by
  classical
  by_cases he : j.outputs.left.value.1 = j.outputs.right.value
  · have ha : align j.outputs.left.value.2 (scoreVerdict j.outputs.right.value) = .result .refute := by
      simpa [review, he] using h
    have hb : j.outputs.left.value.2 = false ∧ scoreVerdict j.outputs.right.value = .refute := by
      cases hm : j.outputs.left.value.2 <;> cases hv : scoreVerdict j.outputs.right.value <;>
        simp [align, hm, hv] at ha ⊢
    exact ⟨he, hb.1, score_refute_sound _ x hx hb.2⟩
  · simp [review, he] at h

def reviewAfterRejoin {ι A B C : Type} [Fintype ι] (active : Cutover.ConfigKey)
    (k : InteractionKey) (i : Inputs A B C) (stages : EvidenceSet) (a : AssemblyEvidence)
    (ref : String) (o : PairOutput (Meaning ι) (ScoreClaim ι))
    (l : PathEvidence .left) (r : PathEvidence .right) (e : RejoinEvidence) : Review :=
  review (rejoin active k i stages a ref o l r e)

theorem failed_rejoin_withheld {ι A B C : Type} [Fintype ι] (active : Cutover.ConfigKey)
    (k : InteractionKey) (i : Inputs A B C) (stages : EvidenceSet) (a : AssemblyEvidence)
    (ref : String) (o : PairOutput (Meaning ι) (ScoreClaim ι))
    (l : PathEvidence .left) (r : PathEvidence .right) (e : RejoinEvidence)
    (h : rejoin active k i stages a ref o l r e = none) :
    reviewAfterRejoin active k i stages a ref o l r e = .result .withheld := by
  simp [reviewAfterRejoin, h, review]

end
end ALLIS.R16D
