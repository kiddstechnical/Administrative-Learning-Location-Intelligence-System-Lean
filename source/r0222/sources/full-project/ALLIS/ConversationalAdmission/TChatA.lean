import ALLIS.ConversationalAdmission.Semantics

namespace ALLIS.ConversationalAdmission

/--
TCHAT-A

For an authenticated ordinary-chat request, the trusted conversational identity
is derived from the server-side session.
-/
theorem TCHAT_A_server_derived_authenticated_identity
    (session : Session)
    (body : BrowserBody)
    (hAuthenticated : session.authenticated = true) :
    (admitOrdinaryChat session body).map
        (fun chat => chat.authenticatedUser)
      =
    some session.identity := by
  unfold admitOrdinaryChat
  rw [hAuthenticated]
  rfl

end ALLIS.ConversationalAdmission
