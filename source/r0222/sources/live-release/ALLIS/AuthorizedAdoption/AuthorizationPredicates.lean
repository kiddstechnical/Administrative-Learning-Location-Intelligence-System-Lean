import ALLIS.AuthorizedAdoption.CryptographicInterfaces

namespace ALLIS.AuthorizedAdoption

/-
Step-12 Sections 10–11.

Authorization is composite.
No individual predicate creates authority by itself.
-/

def Vid
    (a : AuthorizationEnvelope) :
    Prop :=
  validAuthorizationIdSyntax a.authorizationId

def Vdecision
    (a : AuthorizationEnvelope) :
    Prop :=
  a.decision = Decision.approve

def Vclass
    (a : AuthorizationEnvelope) :
    Prop :=
  a.authorityClass = AuthorityClass.bbbGuardian ∨
  a.authorityClass = AuthorityClass.constitutionalGuardian

def Vtime
    (a : AuthorizationEnvelope)
    (currentEpoch : Nat) :
    Prop :=
  a.expiresAt > a.issuedAt ∧
  a.issuedAt ≤ currentEpoch ∧
  currentEpoch ≤ a.expiresAt

def Vproposal
    (c : CandidateEnvelope)
    (a : AuthorizationEnvelope) :
    Prop :=
  c.proposalId = a.proposalId

def Vtargetbind
    (c : CandidateEnvelope)
    (a : AuthorizationEnvelope) :
    Prop :=
  c.target = a.target

def Vprebind
    (c : CandidateEnvelope)
    (a : AuthorizationEnvelope) :
    Prop :=
  c.expectedBeforeHash = a.expectedBeforeHash

def Vcandidate
    (c : CandidateEnvelope)
    (a : AuthorizationEnvelope) :
    Prop :=
  a.candidateContentHash = Hc c

def Venvelope
    (c : CandidateEnvelope)
    (a : AuthorizationEnvelope) :
    Prop :=
  a.candidateEnvelopeHash = some (Henv c)

def Vevaluation
    (c : CandidateEnvelope)
    (a : AuthorizationEnvelope) :
    Prop :=
  a.evaluationHash = He c

def Vsource
    (c : CandidateEnvelope) :
    Prop :=
  c.evaluation.sourceSha256 = Hc c

def Vcompile
    (c : CandidateEnvelope) :
    Prop :=
  c.evaluation.compileOk = true

def Vbenchmark
    (c : CandidateEnvelope) :
    Prop :=
  c.evaluation.benchmarkPassed = true

def Vevalbody
    (c : CandidateEnvelope) :
    Prop :=
  Vsource c ∧
  Vcompile c ∧
  Vbenchmark c

def VenvelopeRequirement
    (requirement : EnvelopeRequirement)
    (c : CandidateEnvelope)
    (a : AuthorizationEnvelope) :
    Prop :=
  match requirement with
  | EnvelopeRequirement.notRequired => True
  | EnvelopeRequirement.required => Venvelope c a

def Vauth
    (requirement : EnvelopeRequirement)
    (c : CandidateEnvelope)
    (a : AuthorizationEnvelope)
    (currentEpoch : Nat)
    (pinnedPublicKey : PublicKey) :
    Prop :=
  Vid a ∧
  Vdecision a ∧
  Vclass a ∧
  Vtime a currentEpoch ∧
  Vproposal c a ∧
  Vtargetbind c a ∧
  Vprebind c a ∧
  Vcandidate c a ∧
  Vevaluation c a ∧
  Vevalbody c ∧
  Vsig a pinnedPublicKey ∧
  VenvelopeRequirement requirement c a

end ALLIS.AuthorizedAdoption
