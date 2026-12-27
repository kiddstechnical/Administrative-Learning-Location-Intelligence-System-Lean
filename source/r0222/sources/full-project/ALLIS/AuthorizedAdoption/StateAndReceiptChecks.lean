import ALLIS.AuthorizedAdoption.StateAndReceiptSemantics

namespace ALLIS.AuthorizedAdoption

theorem vtarget_implies_containment
    (s : GovernedState)
    (t : TargetPath)
    (h : Vtarget s t) :
    Vcontain s t := by
  exact h.1

theorem vtarget_implies_allowance
    (s : GovernedState)
    (t : TargetPath)
    (h : Vtarget s t) :
    Vallow t := by
  exact h.2

theorem reserve_success_implies_fresh
    (a : AuthorizationEnvelope)
    (before after : SpentLedger)
    (h : ReserveSuccess a before after) :
    Vonce a before := by
  exact h.1

theorem reserve_success_implies_spent
    (a : AuthorizationEnvelope)
    (before after : SpentLedger)
    (h : ReserveSuccess a before after) :
    Sspent a after := by
  have hledger := h.2 a.authorizationId
  exact hledger.mpr (Or.inr rfl)

theorem prior_spent_precludes_freshness
    (a : AuthorizationEnvelope)
    (ledger : SpentLedger)
    (hspent : Sspent a ledger) :
    ¬ Vonce a ledger := by
  intro hfresh
  exact hfresh hspent

theorem rreceipt_implies_authorization_id_binding
    (c : CandidateEnvelope)
    (a : AuthorizationEnvelope)
    (resultingState : GovernedState)
    (receipt : ApplicationReceipt)
    (h : Rreceipt c a resultingState receipt) :
    receipt.authorizationId = a.authorizationId := by
  exact h.1

end ALLIS.AuthorizedAdoption
