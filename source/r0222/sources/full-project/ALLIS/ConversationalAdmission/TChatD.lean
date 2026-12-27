import ALLIS.ConversationalAdmission.Semantics

namespace ALLIS.ConversationalAdmission

/--
TCHAT-D

Distinct authenticated server-session identities remain distinct at ordinary
conversational admission, regardless of browser-controlled body content.
-/
theorem TCHAT_D_distinct_authenticated_sessions_remain_identity_isolated
    (sessionA sessionB : Session)
    (bodyA bodyB : BrowserBody)
    (hAuthenticatedA : sessionA.authenticated = true)
    (hAuthenticatedB : sessionB.authenticated = true)
    (hDistinct : sessionA.identity ≠ sessionB.identity) :
    (admitOrdinaryChat sessionA bodyA).map
        (fun chat => chat.authenticatedUser)
      ≠
    (admitOrdinaryChat sessionB bodyB).map
        (fun chat => chat.authenticatedUser) := by
  unfold admitOrdinaryChat
  rw [hAuthenticatedA]
  rw [hAuthenticatedB]
  intro hEqual
  apply hDistinct
  exact Option.some.inj hEqual

end ALLIS.ConversationalAdmission
