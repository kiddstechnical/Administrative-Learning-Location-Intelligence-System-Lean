import ALLIS.AuthorizedAdoption.T12DC

namespace ALLIS.AuthorizedAdoption

/-
Step-12 Section 21 and counterexample CE-001.

FinishClaim is partial.

Successful terminalization from Q3 may reach:
- Q6C TERMINAL_COMPLETED; or
- Q6R TERMINAL_REJECTED.

The controlling bounded model also permits terminalization failure:

Q3
→ FinishClaim fails
→ Q3

This permitted failure path is the basis of the preserved
P12C-09 counterexample.
-/

inductive TerminalDisposition where
  | completed
  | rejected
deriving Repr, DecidableEq

structure TerminalizationAttempt where
  disposition : TerminalDisposition
  before : AdoptionState
  finishSucceeded : Bool
  after : AdoptionState
deriving Repr

def ValidTerminalizationAttempt
    (attempt : TerminalizationAttempt) :
    Prop :=
  attempt.before = AdoptionState.q3WorkerClaimed
  ∧
  (
    (
      attempt.finishSucceeded = true
      ∧
      (
        (
          attempt.disposition = TerminalDisposition.completed
          ∧
          attempt.after = AdoptionState.q6cTerminalCompleted
        )
        ∨
        (
          attempt.disposition = TerminalDisposition.rejected
          ∧
          attempt.after = AdoptionState.q6rTerminalRejected
        )
      )
    )
    ∨
    (
      attempt.finishSucceeded = false
      ∧
      attempt.after = AdoptionState.q3WorkerClaimed
    )
  )

def TerminalTotality :
    Prop :=
  ∀ attempt : TerminalizationAttempt,
    ValidTerminalizationAttempt attempt →
    attempt.before = AdoptionState.q3WorkerClaimed →
    (
      attempt.after = AdoptionState.q6cTerminalCompleted
      ∨
      attempt.after = AdoptionState.q6rTerminalRejected
    )

def CE001 :
    TerminalizationAttempt :=
  {
    disposition := TerminalDisposition.completed
    before := AdoptionState.q3WorkerClaimed
    finishSucceeded := false
    after := AdoptionState.q3WorkerClaimed
  }

theorem CE001_is_valid :
    ValidTerminalizationAttempt CE001 := by
  constructor
  · rfl
  · right
    constructor
    · rfl
    · rfl

theorem CE001_starts_claimed :
    CE001.before = AdoptionState.q3WorkerClaimed := by
  rfl

theorem CE001_finish_claim_fails :
    CE001.finishSucceeded = false := by
  rfl

theorem CE001_remains_claimed :
    CE001.after = AdoptionState.q3WorkerClaimed := by
  rfl

theorem CE001_not_terminal_completed :
    ¬ CE001.after = AdoptionState.q6cTerminalCompleted := by
  intro h
  cases h

theorem CE001_not_terminal_rejected :
    ¬ CE001.after = AdoptionState.q6rTerminalRejected := by
  intro h
  cases h

end ALLIS.AuthorizedAdoption
