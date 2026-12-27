import ALLIS.AuthorizedAdoption.T12DA

namespace ALLIS.AuthorizedAdoption

/-
Step-12 Sections 18–19.

NBB validation is the admission boundary.

The controlling formal model states that successful NBB validation
requires:

Vauth(c,a,tau)
AND
Vallow(t(c))

Authorized spool publication can occur only after successful
NBB validation.

Package existence is therefore distinct from authorized work existence.
-/

structure ExternalPackage where
  candidate : CandidateEnvelope
  authorization : AuthorizationEnvelope
deriving Repr, DecidableEq

abbrev AuthorizedSpoolState := String

structure NBBValidationSuccess
    (requirement : EnvelopeRequirement)
    (x : ExternalPackage)
    (currentEpoch : Nat)
    (pinnedPublicKey : PublicKey) :
    Prop where

  authorizationValid :
    Vauth
      requirement
      x.candidate
      x.authorization
      currentEpoch
      pinnedPublicKey

  targetAllowed :
    Vallow x.candidate.target

structure AuthorizedSpoolPublicationSuccess
    (requirement : EnvelopeRequirement)
    (x : ExternalPackage)
    (spool : AuthorizedSpoolState)
    (currentEpoch : Nat)
    (pinnedPublicKey : PublicKey) :
    Prop where

  nbbValidation :
    NBBValidationSuccess
      requirement
      x
      currentEpoch
      pinnedPublicKey

def PublishSuccess
    (requirement : EnvelopeRequirement)
    (x : ExternalPackage)
    (spool : AuthorizedSpoolState)
    (currentEpoch : Nat)
    (pinnedPublicKey : PublicKey) :
    Prop :=
  AuthorizedSpoolPublicationSuccess
    requirement
    x
    spool
    currentEpoch
    pinnedPublicKey

theorem publish_implies_nbb_validation
    (requirement : EnvelopeRequirement)
    (x : ExternalPackage)
    (spool : AuthorizedSpoolState)
    (currentEpoch : Nat)
    (pinnedPublicKey : PublicKey)
    (h :
      PublishSuccess
        requirement
        x
        spool
        currentEpoch
        pinnedPublicKey) :
    NBBValidationSuccess
      requirement
      x
      currentEpoch
      pinnedPublicKey := by
  exact h.nbbValidation

theorem nbb_validation_implies_valid_authorization
    (requirement : EnvelopeRequirement)
    (x : ExternalPackage)
    (currentEpoch : Nat)
    (pinnedPublicKey : PublicKey)
    (h :
      NBBValidationSuccess
        requirement
        x
        currentEpoch
        pinnedPublicKey) :
    Vauth
      requirement
      x.candidate
      x.authorization
      currentEpoch
      pinnedPublicKey := by
  exact h.authorizationValid

end ALLIS.AuthorizedAdoption
