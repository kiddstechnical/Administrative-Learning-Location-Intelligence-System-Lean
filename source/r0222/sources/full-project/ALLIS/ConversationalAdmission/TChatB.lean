import ALLIS.ConversationalAdmission.Semantics

namespace ALLIS.ConversationalAdmission

/--
TCHAT-B

For the same authenticated server session, changing arbitrary browser-controlled
body content, including claimed identity fields, cannot change the trusted
authenticated conversational identity.
-/
theorem TCHAT_B_browser_identity_is_nonauthoritative
    (session : Session)
    (bodyA bodyB : BrowserBody)
    (hAuthenticated : session.authenticated = true) :
    (admitOrdinaryChat session bodyA).map
        (fun chat => chat.authenticatedUser)
      =
    (admitOrdinaryChat session bodyB).map
        (fun chat => chat.authenticatedUser) := by
  unfold admitOrdinaryChat
  rw [hAuthenticated]
  rfl

end ALLIS.ConversationalAdmission
