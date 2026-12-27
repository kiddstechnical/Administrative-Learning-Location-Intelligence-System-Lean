import ALLIS.AuthorizedAdoption.Types

namespace ALLIS.AuthorizedAdoption

/-
Abstract interfaces for Step-12 Sections 6–9.

These preserve the mathematical interfaces without falsely claiming
that this Lean workstream has proved SHA-256, canonical JSON,
signature implementation, key custody, or production correspondence.
-/

opaque sha256Bytes :
  String → Digest

opaque canonicalJSONEvaluation :
  Evaluation → String

opaque canonicalJSONCandidate :
  CandidateEnvelope → String

opaque canonicalJSONAuthorizationPayload :
  UnsignedAuthorizationPayload → String

opaque hashMessage :
  String → Digest

opaque verifyDetachedSignature :
  PublicKey →
  Digest →
  DetachedSignature →
  Prop

opaque validAuthorizationIdSyntax :
  AuthorizationId → Prop

def Hc
    (c : CandidateEnvelope) :
    Digest :=
  sha256Bytes c.afterContent

def He
    (c : CandidateEnvelope) :
    Digest :=
  sha256Bytes
    (canonicalJSONEvaluation c.evaluation)

def Henv
    (c : CandidateEnvelope) :
    Digest :=
  sha256Bytes
    (canonicalJSONCandidate c)

def Vsig
    (a : AuthorizationEnvelope)
    (pinnedPublicKey : PublicKey) :
    Prop :=
  verifyDetachedSignature
    pinnedPublicKey
    (hashMessage
      (canonicalJSONAuthorizationPayload
        (unsignedPayload a)))
    a.signature

end ALLIS.AuthorizedAdoption
