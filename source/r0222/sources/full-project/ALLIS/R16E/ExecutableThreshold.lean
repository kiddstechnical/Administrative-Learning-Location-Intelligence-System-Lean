import ALLISR16D

/-! Exact integer inputs, interpreted as real observations. The executable
analyzer refines the unrestricted-real R16D semantics, not bounded or
correlated completions. No permission, provenance, or production decision. -/
namespace ALLIS.R16E
open ALLIS.R16B ALLIS.R16C ALLIS.R16D

abbrev IntObservation (ι : Type) := ι → Option ℤ

def observedScore {ι : Type} [Fintype ι] (s : IntObservation ι) (c : ι → ℤ) : ℤ :=
  ALLIS.Q7C.responseScore (fun i => (s i).getD 0) c

def executableVerdict {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : IntObservation ι) (c : ι → ℤ) (t : ℤ) : ALLIS.Q9F.Verdict :=
  if ∀ i, s i = none → c i = 0 then
    if t ≤ observedScore s c then .support else .refute
  else .ambiguous

noncomputable def liftClaim {ι : Type} (s : IntObservation ι) (c : ι → ℤ) (t : ℤ) : ScoreClaim ι :=
  ⟨fun i => (s i).map (fun v => (v : ℝ)), fun i => (c i : ℝ), (t : ℝ)⟩

theorem lift_missing_iff {ι : Type} (s : IntObservation ι) (c : ι → ℤ) (t : ℤ) (i : ι) :
    (liftClaim s c t).observations i = none ↔ s i = none := by
  cases h : s i <;> simp [liftClaim, h]

theorem lift_score {ι : Type} [Fintype ι] (s : IntObservation ι) (c : ι → ℤ) (t : ℤ) :
    realScore (fillZero (liftClaim s c t).observations) (liftClaim s c t).weights =
      (observedScore s c : ℝ) := by
  have hf : fillZero (liftClaim s c t).observations = (fun i => (((s i).getD 0 : ℤ) : ℝ)) := by
    funext i
    cases h : s i <;> simp [fillZero, liftClaim, h]
  rw [hf]
  exact (integer_score_cast (fun i => (s i).getD 0) c).symm

theorem lift_holds_iff {ι : Type} [Fintype ι] (s : IntObservation ι) (c : ι → ℤ) (t : ℤ) :
    holds (liftClaim s c t) (fillZero (liftClaim s c t).observations) ↔ t ≤ observedScore s c := by
  unfold holds
  rw [lift_score]
  change (t : ℝ) ≤ (observedScore s c : ℝ) ↔ t ≤ observedScore s c
  norm_cast

theorem executable_refines {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : IntObservation ι) (c : ι → ℤ) (t : ℤ) :
    executableVerdict s c t = scoreVerdict (liftClaim s c t) := by
  by_cases h : ∀ i, s i = none → c i = 0
  · have hz : ∀ i, (liftClaim s c t).observations i = none → (liftClaim s c t).weights i = 0 := by
      intro i hi
      have hc := h i ((lift_missing_iff s c t i).mp hi)
      change (c i : ℝ) = 0
      simp [hc]
    have hv := determined_score_verdict (liftClaim s c t) hz
    by_cases ht : t ≤ observedScore s c
    · rw [hv.1 ((lift_holds_iff s c t).mpr ht)]
      simp only [executableVerdict, if_pos h, if_pos ht]
    · have hn : ¬ holds (liftClaim s c t) (fillZero (liftClaim s c t).observations) :=
        fun hp => ht ((lift_holds_iff s c t).mp hp)
      rw [hv.2 hn]
      simp only [executableVerdict, if_pos h, if_neg ht]
  · have hw : ∃ i, s i = none ∧ c i ≠ 0 := by
      by_contra hn
      apply h
      intro i hi
      by_contra hc
      exact hn ⟨i, hi, hc⟩
    obtain ⟨i, hi, hc⟩ := hw
    have hr : (liftClaim s c t).weights i ≠ 0 := by
      change (c i : ℝ) ≠ 0
      exact_mod_cast hc
    rw [active_missing_ambiguous (liftClaim s c t) i ((lift_missing_iff s c t i).mpr hi) hr]
    simp [executableVerdict, h]

theorem executable_support_sound {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : IntObservation ι) (c : ι → ℤ) (t : ℤ) (x : ι → ℝ)
    (hx : Completion (liftClaim s c t).observations x)
    (h : executableVerdict s c t = .support) : holds (liftClaim s c t) x := by
  rw [executable_refines] at h
  exact score_support_sound _ x hx h

theorem executable_refute_sound {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : IntObservation ι) (c : ι → ℤ) (t : ℤ) (x : ι → ℝ)
    (hx : Completion (liftClaim s c t).observations x)
    (h : executableVerdict s c t = .refute) : ¬ holds (liftClaim s c t) x := by
  rw [executable_refines] at h
  exact score_refute_sound _ x hx h

theorem executable_active_missing {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : IntObservation ι) (c : ι → ℤ) (t : ℤ) (i : ι)
    (hi : s i = none) (hc : c i ≠ 0) : executableVerdict s c t = .ambiguous := by
  have hn : ¬ (∀ j, s j = none → c j = 0) := fun h => hc (h i hi)
  simp [executableVerdict, hn]

end ALLIS.R16E
