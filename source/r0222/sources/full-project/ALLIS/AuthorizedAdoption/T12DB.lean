import ALLIS.AuthorizedAdoption.NBBAndPublicationSemantics

namespace ALLIS.AuthorizedAdoption

/-
T12D-B — Invalid-authorization fail-closed theorem.

Controlling Step-12 statement:

¬ Vauth
→
¬ Publish

Equivalent operational statement:

InvalidExternalAuthorization
→
NoAuthorizedSpoolPublication

This theorem proves the bounded logical implication in the translated
formal model.

The existing Step-12 correspondence-verified runtime evidence remains
a separate evidence layer.
-/

theorem T12D_B_invalid_authorization_fail_closed
    (requirement : EnvelopeRequirement)
    (x : ExternalPackage)
    (spool : AuthorizedSpoolState)
    (currentEpoch : Nat)
    (pinnedPublicKey : PublicKey)
    (invalidAuthorization :
      ¬ Vauth
          requirement
          x.candidate
          x.authorization
          currentEpoch
          pinnedPublicKey) :
    ¬ PublishSuccess
        requirement
        x
        spool
        currentEpoch
        pinnedPublicKey := by

  intro publication

  have nbbValid :
      NBBValidationSuccess
        requirement
        x
        currentEpoch
        pinnedPublicKey :=
    publish_implies_nbb_validation
      requirement
      x
      spool
      currentEpoch
      pinnedPublicKey
      publication

  have authorizationValid :
      Vauth
        requirement
        x.candidate
        x.authorization
        currentEpoch
        pinnedPublicKey :=
    nbb_validation_implies_valid_authorization
      requirement
      x
      currentEpoch
      pinnedPublicKey
      nbbValid

  exact invalidAuthorization authorizationValid

end ALLIS.AuthorizedAdoption
