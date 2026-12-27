import ALLIS.AuthorizedAdoption.AuthorizedApplicationSemantics

namespace ALLIS.AuthorizedAdoption

/-
T12D-A — Authorized-application gating theorem.

Controlling Step-12 statement:

M_auth
→ V_auth
∧ V_target
∧ V_pre
∧ V_once
∧ S_spent
∧ R_receipt

Because the Lean translation makes the post-reservation ledger,
resulting governed state, and receipt explicit objects, the theorem
returns the successful run as a witness.

This theorem concerns the translated bounded formal model.

It does not by itself establish:
- positive production observation;
- source/runtime correspondence for this Lean translation;
- universal production-mutation safety; or
- whole-system proof.
-/

theorem T12D_A_authorized_application_gating
    (requirement : EnvelopeRequirement)
    (c : CandidateEnvelope)
    (a : AuthorizationEnvelope)
    (initialState : GovernedState)
    (currentEpoch : Nat)
    (pinnedPublicKey : PublicKey)
    (h :
      Mauth
        requirement
        c
        a
        initialState
        currentEpoch
        pinnedPublicKey) :
    ∃ run :
        AuthorizedApplicationSuccess
          requirement
          c
          a
          initialState
          currentEpoch
          pinnedPublicKey,
      Vauth
          requirement
          c
          a
          currentEpoch
          pinnedPublicKey
      ∧ Vtarget
          initialState
          c.target
      ∧ Vpre
          c
          initialState
      ∧ Vonce
          a
          initialState.spentLedger
      ∧ Sspent
          a
          run.reservedLedger
      ∧ Rreceipt
          c
          a
          run.resultingState
          run.receipt := by

  rcases h with ⟨run⟩

  refine ⟨run, ?_⟩

  constructor
  · exact run.authorizationValid

  constructor
  · exact run.targetValid

  constructor
  · exact run.prestateValid

  constructor
  · exact
      reserve_success_implies_fresh
        a
        initialState.spentLedger
        run.reservedLedger
        run.reservationSucceeded

  constructor
  · exact
      reserve_success_implies_spent
        a
        initialState.spentLedger
        run.reservedLedger
        run.reservationSucceeded

  · exact run.receiptValid

theorem T12D_A_target_safety_expansion
    (requirement : EnvelopeRequirement)
    (c : CandidateEnvelope)
    (a : AuthorizationEnvelope)
    (initialState : GovernedState)
    (currentEpoch : Nat)
    (pinnedPublicKey : PublicKey)
    (h :
      Mauth
        requirement
        c
        a
        initialState
        currentEpoch
        pinnedPublicKey) :
    Vcontain initialState c.target ∧
    Vallow c.target := by

  rcases h with ⟨run⟩

  constructor

  · exact
      vtarget_implies_containment
        initialState
        c.target
        run.targetValid

  · exact
      vtarget_implies_allowance
        initialState
        c.target
        run.targetValid

end ALLIS.AuthorizedAdoption
