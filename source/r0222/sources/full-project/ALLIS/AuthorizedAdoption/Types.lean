namespace ALLIS.AuthorizedAdoption

/-
Step-12 bounded authorized-adoption type layer.

Source:
DGM_PRODUCTION_AUTHORIZED_ADOPTION_MODEL_V1

This translates the formal objects and state identifiers.
It proves no Step-12 theorem.
-/

abbrev ProposalId := String
abbrev TargetPath := String
abbrev Digest := String
abbrev AuthorizationId := String
abbrev ApprovingIdentity := String
abbrev DetachedSignature := String
abbrev PublicKey := String
abbrev CandidateScores := String
abbrev ExpectedTests := String

structure Evaluation where
  sourceSha256 : Digest
  compileOk : Bool
  benchmarkPassed : Bool
deriving Repr, DecidableEq

structure CandidateEnvelope where
  proposalId : ProposalId
  target : TargetPath
  expectedBeforeHash : Digest
  afterContent : String
  evaluation : Evaluation
  scores : CandidateScores
  expectedTests : ExpectedTests
deriving Repr, DecidableEq

inductive Decision where
  | approve
  | other (raw : String)
deriving Repr, DecidableEq

inductive AuthorityClass where
  | bbbGuardian
  | constitutionalGuardian
  | other (raw : String)
deriving Repr, DecidableEq

structure AuthorizationEnvelope where
  authorizationId : AuthorizationId
  proposalId : ProposalId
  decision : Decision
  candidateContentHash : Digest
  candidateEnvelopeHash : Option Digest
  evaluationHash : Digest
  target : TargetPath
  expectedBeforeHash : Digest
  approvingIdentity : ApprovingIdentity
  authorityClass : AuthorityClass
  issuedAt : Nat
  expiresAt : Nat
  signature : DetachedSignature
deriving Repr, DecidableEq

structure UnsignedAuthorizationPayload where
  authorizationId : AuthorizationId
  proposalId : ProposalId
  decision : Decision
  candidateContentHash : Digest
  candidateEnvelopeHash : Option Digest
  evaluationHash : Digest
  target : TargetPath
  expectedBeforeHash : Digest
  approvingIdentity : ApprovingIdentity
  authorityClass : AuthorityClass
  issuedAt : Nat
  expiresAt : Nat
deriving Repr, DecidableEq

def unsignedPayload
    (a : AuthorizationEnvelope) :
    UnsignedAuthorizationPayload :=
  {
    authorizationId := a.authorizationId
    proposalId := a.proposalId
    decision := a.decision
    candidateContentHash := a.candidateContentHash
    candidateEnvelopeHash := a.candidateEnvelopeHash
    evaluationHash := a.evaluationHash
    target := a.target
    expectedBeforeHash := a.expectedBeforeHash
    approvingIdentity := a.approvingIdentity
    authorityClass := a.authorityClass
    issuedAt := a.issuedAt
    expiresAt := a.expiresAt
  }

inductive AdoptionState where
  | q0ExternalPackage
  | q1NbbValidated
  | q2IncomingSpool
  | q3WorkerClaimed
  | q4AuthorizedApplyGate
  | q5aAuthorizedApplied
  | q6cTerminalCompleted
  | q6rTerminalRejected
deriving Repr, DecidableEq

inductive EnvelopeRequirement where
  | notRequired
  | required
deriving Repr, DecidableEq

end ALLIS.AuthorizedAdoption
