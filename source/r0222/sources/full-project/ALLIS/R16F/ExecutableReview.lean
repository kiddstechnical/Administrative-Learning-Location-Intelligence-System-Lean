import ALLISR16E

/-! Exact integer dual-cortex review, reusing the existing assembly and rejoin
boundary. Receipts and evidence are still externally supplied; this is not
an authentication, provenance, disclosure, or production mechanism. -/
namespace ALLIS.R16F
open ALLIS.R16E
open ALLIS.Computational.CognitiveComposition
open ALLIS.Computational.DualCortex
open ALLIS.ProductionClosure

structure IntClaim (ι : Type) where
  observations : IntObservation ι
  weights : ι → ℤ
  threshold : ℤ

abbrev Meaning (ι : Type) := IntClaim ι × Bool

noncomputable def lift {ι : Type} (q : IntClaim ι) : ALLIS.R16D.ScoreClaim ι :=
  liftClaim q.observations q.weights q.threshold

def sameClaim {ι : Type} [Fintype ι] [DecidableEq ι] (a b : IntClaim ι) : Bool :=
  decide (a.threshold = b.threshold ∧ (∀ i, a.observations i = b.observations i) ∧
    (∀ i, a.weights i = b.weights i))

private theorem option_cast_injective (a b : Option ℤ)
    (h : a.map (fun v => (v : ℝ)) = b.map (fun v => (v : ℝ))) : a = b := by
  cases a with
  | none => cases b <;> simp_all
  | some a =>
    cases b with
    | none => simp at h
    | some b =>
      change some (a : ℝ) = some (b : ℝ) at h
      have hr : (a : ℝ) = (b : ℝ) := Option.some.inj h
      have hi : a = b := by exact_mod_cast hr
      rw [hi]

theorem same_claim_iff {ι : Type} [Fintype ι] [DecidableEq ι] (a b : IntClaim ι) :
    sameClaim a b = true ↔ lift a = lift b := by
  constructor
  · intro h
    unfold sameClaim at h
    obtain ⟨ht, hs, hc⟩ := of_decide_eq_true h
    have he : a = b := by
      cases a with
      | mk sa ca ta =>
        cases b with
        | mk sb cb tb =>
          change ta = tb at ht
          have hso : sa = sb := funext hs
          have hco : ca = cb := funext hc
          subst tb
          subst sb
          subst cb
          rfl
    exact congrArg lift he
  · intro h
    have ht := congrArg ALLIS.R16D.ScoreClaim.threshold h
    change (a.threshold : ℝ) = (b.threshold : ℝ) at ht
    have ht' : a.threshold = b.threshold := by exact_mod_cast ht
    have hs : ∀ i, a.observations i = b.observations i := by
      intro i
      have hi := congrFun (congrArg ALLIS.R16D.ScoreClaim.observations h) i
      exact option_cast_injective _ _ hi
    have hc : ∀ i, a.weights i = b.weights i := by
      intro i
      have hi := congrFun (congrArg ALLIS.R16D.ScoreClaim.weights h) i
      change (a.weights i : ℝ) = (b.weights i : ℝ) at hi
      exact_mod_cast hi
    simp [sameClaim, ht', hs, hc]

def executableReview {ι : Type} [Fintype ι] [DecidableEq ι]
    (j : Option (Joined (Meaning ι) (IntClaim ι))) : ALLIS.R16D.Review :=
  match j with
  | none => .result .withheld
  | some v =>
    if sameClaim v.outputs.left.value.1 v.outputs.right.value then
      ALLIS.R16D.align v.outputs.left.value.2
        (executableVerdict v.outputs.right.value.observations v.outputs.right.value.weights
          v.outputs.right.value.threshold)
    else .conflict

noncomputable def liftOutputs {ι : Type} (o : PairOutput (Meaning ι) (IntClaim ι)) :
    PairOutput (ALLIS.R16D.Meaning ι) (ALLIS.R16D.ScoreClaim ι) :=
  ⟨⟨o.left.receipt, (lift o.left.value.1, o.left.value.2)⟩, ⟨o.right.receipt, lift o.right.value⟩⟩

noncomputable def liftJoined {ι : Type} (j : Joined (Meaning ι) (IntClaim ι)) :
    Joined (ALLIS.R16D.Meaning ι) (ALLIS.R16D.ScoreClaim ι) :=
  ⟨j.interaction, j.inputPacketRef, liftOutputs j.outputs⟩

theorem executable_review_refines {ι : Type} [Fintype ι] [DecidableEq ι]
    (j : Option (Joined (Meaning ι) (IntClaim ι))) :
    executableReview j = ALLIS.R16D.review (j.map liftJoined) := by
  classical
  cases j with
  | none => rfl
  | some v =>
    let a := v.outputs.left.value.1
    let b := v.outputs.right.value
    change (if sameClaim a b then ALLIS.R16D.align v.outputs.left.value.2
      (executableVerdict b.observations b.weights b.threshold) else .conflict) =
      (if lift a = lift b then ALLIS.R16D.align v.outputs.left.value.2
      (ALLIS.R16D.scoreVerdict (lift b)) else .conflict)
    by_cases h : sameClaim a b = true
    · have he := (same_claim_iff a b).mp h
      rw [if_pos h, if_pos he, executable_refines] <;> rfl
    · have he : lift a ≠ lift b := fun he => h ((same_claim_iff a b).mpr he)
      rw [if_neg h, if_neg he]

def executableReviewAfterRejoin {ι A B C : Type} [Fintype ι] [DecidableEq ι]
    (active : Cutover.ConfigKey) (k : InteractionKey) (i : Inputs A B C)
    (stages : EvidenceSet) (a : AssemblyEvidence) (ref : String)
    (o : PairOutput (Meaning ι) (IntClaim ι)) (l : PathEvidence .left)
    (r : PathEvidence .right) (e : RejoinEvidence) : ALLIS.R16D.Review :=
  executableReview (rejoin active k i stages a ref o l r e)

theorem rejoin_lift {ι A B C : Type} (active : Cutover.ConfigKey) (k : InteractionKey)
    (i : Inputs A B C) (stages : EvidenceSet) (a : AssemblyEvidence) (ref : String)
    (o : PairOutput (Meaning ι) (IntClaim ι)) (l : PathEvidence .left)
    (r : PathEvidence .right) (e : RejoinEvidence) :
    rejoin active k i stages a ref (liftOutputs o) l r e =
      (rejoin active k i stages a ref o l r e).map liftJoined := by
  cases hp : assemble active k i stages a with
  | none => simp [rejoin, hp]
  | some p =>
    have hg' : rejoinGate active p ref (liftOutputs o) l r e = rejoinGate active p ref o l r e := rfl
    by_cases hg : rejoinGate active p ref o l r e = true
    · simp [rejoin, hp, hg', hg, liftJoined]
    · simp [rejoin, hp, hg', hg]

theorem after_rejoin_refines {ι A B C : Type} [Fintype ι] [DecidableEq ι]
    (active : Cutover.ConfigKey) (k : InteractionKey) (i : Inputs A B C)
    (stages : EvidenceSet) (a : AssemblyEvidence) (ref : String)
    (o : PairOutput (Meaning ι) (IntClaim ι)) (l : PathEvidence .left)
    (r : PathEvidence .right) (e : RejoinEvidence) :
    executableReviewAfterRejoin active k i stages a ref o l r e =
      ALLIS.R16D.reviewAfterRejoin active k i stages a ref (liftOutputs o) l r e := by
  unfold executableReviewAfterRejoin ALLIS.R16D.reviewAfterRejoin
  rw [rejoin_lift]
  exact executable_review_refines _

theorem failed_rejoin_withheld {ι A B C : Type} [Fintype ι] [DecidableEq ι]
    (active : Cutover.ConfigKey) (k : InteractionKey) (i : Inputs A B C)
    (stages : EvidenceSet) (a : AssemblyEvidence) (ref : String)
    (o : PairOutput (Meaning ι) (IntClaim ι)) (l : PathEvidence .left)
    (r : PathEvidence .right) (e : RejoinEvidence)
    (h : rejoin active k i stages a ref o l r e = none) :
    executableReviewAfterRejoin active k i stages a ref o l r e = .result .withheld := by
  simp [executableReviewAfterRejoin, h, executableReview]

theorem mismatch_conflict {ι : Type} [Fintype ι] [DecidableEq ι]
    (j : Joined (Meaning ι) (IntClaim ι))
    (h : sameClaim j.outputs.left.value.1 j.outputs.right.value = false) :
    executableReview (some j) = .conflict := by
  simp [executableReview, h]

theorem review_support_sound {ι : Type} [Fintype ι] [DecidableEq ι]
    (j : Joined (Meaning ι) (IntClaim ι)) (x : ι → ℝ)
    (hx : ALLIS.R16B.Completion (lift j.outputs.right.value).observations x)
    (h : executableReview (some j) = .result .support) :
    lift j.outputs.left.value.1 = lift j.outputs.right.value ∧
      j.outputs.left.value.2 = true ∧ ALLIS.R16D.holds (lift j.outputs.right.value) x := by
  rw [executable_review_refines] at h
  exact ALLIS.R16D.review_support_sound (liftJoined j) x hx h

theorem review_refute_sound {ι : Type} [Fintype ι] [DecidableEq ι]
    (j : Joined (Meaning ι) (IntClaim ι)) (x : ι → ℝ)
    (hx : ALLIS.R16B.Completion (lift j.outputs.right.value).observations x)
    (h : executableReview (some j) = .result .refute) :
    lift j.outputs.left.value.1 = lift j.outputs.right.value ∧
      j.outputs.left.value.2 = false ∧ ¬ ALLIS.R16D.holds (lift j.outputs.right.value) x := by
  rw [executable_review_refines] at h
  exact ALLIS.R16D.review_refute_sound (liftJoined j) x hx h

end ALLIS.R16F
