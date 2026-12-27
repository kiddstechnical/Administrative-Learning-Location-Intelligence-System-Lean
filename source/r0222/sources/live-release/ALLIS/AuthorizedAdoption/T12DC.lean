import ALLIS.AuthorizedAdoption.WorkerClaimSemantics

namespace ALLIS.AuthorizedAdoption

/-
T12D-C — Empty-spool non-application theorem.

Controlling Step-12 statement:

Incoming(q_s) = empty
→
Claim(q_s) = empty
→
NoAuthorizedApply

State interpretation:

Q2 empty
→
Q3 not reached
→
Q4 not reached

This theorem concerns the translated bounded worker-claim model.

It does not establish arbitrary scheduler behavior or whole-system safety.
-/

theorem T12D_C_empty_spool_non_application
    (spool : WorkerSpoolState)
    (run : WorkerIteration spool)
    (emptyIncoming :
      Incoming spool = []) :
    ClaimEmpty run ∧
    NoAuthorizedApply run := by

  have emptyClaim :
      ClaimEmpty run :=
    empty_incoming_implies_empty_claim
      spool
      run
      emptyIncoming

  have noApply :
      NoAuthorizedApply run :=
    empty_claim_implies_no_authorized_apply
      spool
      run
      emptyClaim

  exact ⟨emptyClaim, noApply⟩

end ALLIS.AuthorizedAdoption
