import ALLIS.AuthorizedAdoption.TerminalizationSemantics

namespace ALLIS.AuthorizedAdoption

/-
P12C-09 — Terminal totality.

Proposed Step-12 statement:

Q3
→
Q6C OR Q6R

The proposition is not merely unproven.

CE-001 provides a valid bounded counterexample:
- record begins at Q3;
- FinishClaim fails;
- record remains at Q3;
- record reaches neither Q6C nor Q6R.

The universal proposition is therefore false in the translated
bounded formal model.

The narrower proposition conditioned on successful FinishClaim
is intentionally not promoted here.
-/

theorem P12C_09_terminal_totality_disproven :
    ¬ TerminalTotality := by

  intro terminalTotality

  have terminalResult :
      CE001.after = AdoptionState.q6cTerminalCompleted
      ∨
      CE001.after = AdoptionState.q6rTerminalRejected :=
    terminalTotality
      CE001
      CE001_is_valid
      CE001_starts_claimed

  cases terminalResult with
  | inl completed =>
      exact CE001_not_terminal_completed completed

  | inr rejected =>
      exact CE001_not_terminal_rejected rejected

theorem P12C_09_counterexample_witness :
    ∃ attempt : TerminalizationAttempt,
      ValidTerminalizationAttempt attempt
      ∧ attempt.before = AdoptionState.q3WorkerClaimed
      ∧ attempt.finishSucceeded = false
      ∧ attempt.after = AdoptionState.q3WorkerClaimed
      ∧ ¬ attempt.after = AdoptionState.q6cTerminalCompleted
      ∧ ¬ attempt.after = AdoptionState.q6rTerminalRejected := by

  exact ⟨
    CE001,
    CE001_is_valid,
    CE001_starts_claimed,
    CE001_finish_claim_fails,
    CE001_remains_claimed,
    CE001_not_terminal_completed,
    CE001_not_terminal_rejected
  ⟩

end ALLIS.AuthorizedAdoption
