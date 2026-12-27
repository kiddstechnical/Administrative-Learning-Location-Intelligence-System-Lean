import ALLIS.AuthorizedAdoption.StateAndReceiptChecks

namespace ALLIS.AuthorizedAdoption

/-
Step-12 Section 17 — Authorized-application success semantics.

The controlling Step-12 model states that a successful authorized
application can return only through the ordered sequence:

Vauth
→ Vtarget
→ Vpre
→ Reserve_s
→ GApply
→ PoststateCheck
→ Receipt

The public Step-12 formal model does not separately define the
internal mathematical implementation of GApply or PoststateCheck.

They therefore remain abstract successful-transition interfaces.

This file does not establish production correspondence.
It does not establish T12D-A by itself.
-/

opaque GovernedApplySuccess :
  CandidateEnvelope →
  GovernedState →
  GovernedState →
  Prop

opaque PoststateCheckSuccess :
  CandidateEnvelope →
  GovernedState →
  Prop

structure AuthorizedApplicationSuccess
    (requirement : EnvelopeRequirement)
    (c : CandidateEnvelope)
    (a : AuthorizationEnvelope)
    (initialState : GovernedState)
    (currentEpoch : Nat)
    (pinnedPublicKey : PublicKey) where

  reservedLedger : SpentLedger

  resultingState : GovernedState

  receipt : ApplicationReceipt

  authorizationValid :
    Vauth
      requirement
      c
      a
      currentEpoch
      pinnedPublicKey

  targetValid :
    Vtarget
      initialState
      c.target

  prestateValid :
    Vpre
      c
      initialState

  reservationSucceeded :
    ReserveSuccess
      a
      initialState.spentLedger
      reservedLedger

  governedApplySucceeded :
    GovernedApplySuccess
      c
      initialState
      resultingState

  poststateCheckSucceeded :
    PoststateCheckSuccess
      c
      resultingState

  receiptValid :
    Rreceipt
      c
      a
      resultingState
      receipt

def Mauth
    (requirement : EnvelopeRequirement)
    (c : CandidateEnvelope)
    (a : AuthorizationEnvelope)
    (initialState : GovernedState)
    (currentEpoch : Nat)
    (pinnedPublicKey : PublicKey) :
    Prop :=
  Nonempty
    (AuthorizedApplicationSuccess
      requirement
      c
      a
      initialState
      currentEpoch
      pinnedPublicKey)

end ALLIS.AuthorizedAdoption
