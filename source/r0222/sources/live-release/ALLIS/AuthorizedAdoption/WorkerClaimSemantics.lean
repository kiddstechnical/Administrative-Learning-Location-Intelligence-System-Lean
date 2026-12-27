import ALLIS.AuthorizedAdoption.T12DB

namespace ALLIS.AuthorizedAdoption

/-
Step-12 Section 20 — Worker claim semantics.

Controlling source model:

Claim(q_s) =
  r        when some r exists in Incoming(q_s)
  empty    when Incoming(q_s) is empty

When no record exists, the worker iteration ends without invoking
the authorized-apply path.

The Step-12 model does not specify which record is selected when
multiple incoming records exist.

This Lean translation therefore preserves the bounded property without
inventing FIFO, LIFO, head-selection, or other scheduling behavior.
-/

structure WorkerSpoolState where
  incoming : List ExternalPackage
deriving Repr

def Incoming
    (spool : WorkerSpoolState) :
    List ExternalPackage :=
  spool.incoming

structure WorkerIteration
    (spool : WorkerSpoolState) where

  claimed :
    Option ExternalPackage

  claimEmptyIffIncomingEmpty :
    claimed = none ↔
    Incoming spool = []

  authorizedApplyInvoked :
    Prop

  authorizedApplyRequiresClaim :
    authorizedApplyInvoked →
    ∃ record : ExternalPackage,
      claimed = some record

def ClaimEmpty
    {spool : WorkerSpoolState}
    (run : WorkerIteration spool) :
    Prop :=
  run.claimed = none

def NoAuthorizedApply
    {spool : WorkerSpoolState}
    (run : WorkerIteration spool) :
    Prop :=
  ¬ run.authorizedApplyInvoked

theorem empty_incoming_implies_empty_claim
    (spool : WorkerSpoolState)
    (run : WorkerIteration spool)
    (h : Incoming spool = []) :
    ClaimEmpty run := by

  exact
    run.claimEmptyIffIncomingEmpty.mpr h

theorem empty_claim_implies_no_authorized_apply
    (spool : WorkerSpoolState)
    (run : WorkerIteration spool)
    (hEmpty : ClaimEmpty run) :
    NoAuthorizedApply run := by

  intro hApply

  obtain ⟨record, hClaim⟩ :=
    run.authorizedApplyRequiresClaim hApply

  rw [hEmpty] at hClaim

  cases hClaim

end ALLIS.AuthorizedAdoption
