import ALLIS.AuthorizedAdoption.AuthorizationPredicates

namespace ALLIS.AuthorizedAdoption

/-
Step-12 Sections 12–16.

Models:
- target containment and allowlisting interfaces;
- composite target safety;
- current-state hashing;
- prestate correspondence;
- one-use authorization state;
- successful spent reservation;
- application receipt binding.

Filesystem resolution and target policy remain abstract interfaces.
-/

abbrev GovernedRoot := String
abbrev SpentLedger := AuthorizationId → Prop

structure GovernedState where
  root : GovernedRoot
  currentText : TargetPath → String
  spentLedger : SpentLedger

opaque resolveWithinRoot :
  GovernedRoot → TargetPath → Prop

opaque governedTargetAllowed :
  TargetPath → Prop

def Vcontain
    (s : GovernedState)
    (t : TargetPath) :
    Prop :=
  resolveWithinRoot s.root t

def Vallow
    (t : TargetPath) :
    Prop :=
  governedTargetAllowed t

def Vtarget
    (s : GovernedState)
    (t : TargetPath) :
    Prop :=
  Vcontain s t ∧ Vallow t

def CurrentText
    (s : GovernedState)
    (t : TargetPath) :
    String :=
  s.currentText t

def Hcurrent
    (s : GovernedState)
    (t : TargetPath) :
    Digest :=
  sha256Bytes (CurrentText s t)

def Vpre
    (c : CandidateEnvelope)
    (s : GovernedState) :
    Prop :=
  Hcurrent s c.target = c.expectedBeforeHash

def Vonce
    (a : AuthorizationEnvelope)
    (ledger : SpentLedger) :
    Prop :=
  ¬ ledger a.authorizationId

def ReservedLedger
    (a : AuthorizationEnvelope)
    (before : SpentLedger)
    (after : SpentLedger) :
    Prop :=
  ∀ authorizationId,
    after authorizationId ↔
      before authorizationId ∨
      authorizationId = a.authorizationId

def ReserveSuccess
    (a : AuthorizationEnvelope)
    (before : SpentLedger)
    (after : SpentLedger) :
    Prop :=
  Vonce a before ∧
  ReservedLedger a before after

def Sspent
    (a : AuthorizationEnvelope)
    (ledger : SpentLedger) :
    Prop :=
  ledger a.authorizationId

structure ApplicationReceipt where
  authorizationId : AuthorizationId
  proposalId : ProposalId
  candidateContentHash : Digest
  evaluationHash : Digest
  target : TargetPath
  authorizedPrestateHash : Digest
  resultingTargetHash : Digest
  signatureVerified : Bool
  oneUseAuthorizationHandled : Bool
  durableCreated : Bool
deriving Repr, DecidableEq

def Rreceipt
    (c : CandidateEnvelope)
    (a : AuthorizationEnvelope)
    (resultingState : GovernedState)
    (receipt : ApplicationReceipt) :
    Prop :=
  receipt.authorizationId = a.authorizationId ∧
  receipt.proposalId = c.proposalId ∧
  receipt.candidateContentHash = Hc c ∧
  receipt.evaluationHash = He c ∧
  receipt.target = c.target ∧
  receipt.authorizedPrestateHash = c.expectedBeforeHash ∧
  receipt.resultingTargetHash =
    Hcurrent resultingState c.target ∧
  receipt.signatureVerified = true ∧
  receipt.oneUseAuthorizationHandled = true ∧
  receipt.durableCreated = true

end ALLIS.AuthorizedAdoption
