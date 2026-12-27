import ALLIS.ConversationalAdmission.Semantics

namespace ALLIS.ConversationalAdmission

/--
TCHAT-C

If the authenticated server session does not contain a canonical scalar user
identifier, ordinary conversational admission does not invent one.
-/
theorem TCHAT_C_canonical_scalar_user_id_not_invented
    (session : Session)
    (body : BrowserBody)
    (hAuthenticated : session.authenticated = true)
    (hNoCanonical : session.canonicalUserId = none) :
    (admitOrdinaryChat session body).map
        (fun chat => chat.canonicalUserId)
      =
    some none := by
  unfold admitOrdinaryChat
  rw [hAuthenticated]
  rw [hNoCanonical]
  rfl

end ALLIS.ConversationalAdmission
