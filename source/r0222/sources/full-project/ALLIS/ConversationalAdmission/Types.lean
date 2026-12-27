namespace ALLIS.ConversationalAdmission

/--
A bounded abstract identity used only by the conversational-admission model.

This is not a claim that production identity is represented by `Nat`.
The concrete implementation correspondence remains a separate workstream.
-/
abbrev UserIdentity := Nat

/--
The trusted server-side session material visible to the admission model.
-/
structure Session where
  authenticated : Bool
  identity : UserIdentity
  canonicalUserId : Option Nat
deriving Repr, DecidableEq

/--
Browser-controlled ordinary-chat input.

The claimed identity fields deliberately exist in the model so that the
formal theorems can show that browser claims do not become trusted identity.
-/
structure BrowserBody where
  message : String
  claimedIdentity : Option UserIdentity
  claimedUserId : Option Nat
deriving Repr, DecidableEq

/--
Authority effects that ordinary conversational admission must not manufacture.
-/
structure AuthorityState where
  issued : Bool
  claimed : Bool
  consumed : Bool
  adopted : Bool
  governedMutationAuthorized : Bool
  secretDisclosureAuthorized : Bool
deriving Repr, DecidableEq

/--
The bounded result of successful ordinary-chat admission.
-/
structure AdmittedChat where
  message : String
  authenticatedUser : UserIdentity
  canonicalUserId : Option Nat
  authority : AuthorityState
deriving Repr, DecidableEq

end ALLIS.ConversationalAdmission
