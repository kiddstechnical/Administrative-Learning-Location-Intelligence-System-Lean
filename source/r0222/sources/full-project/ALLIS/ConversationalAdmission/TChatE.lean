import ALLIS.ConversationalAdmission.Semantics

namespace ALLIS.ConversationalAdmission

/--
TCHAT-E

Successful ordinary conversational admission carries the explicit no-authority
state. It does not itself issue, claim, consume, adopt, or authorize governed
mutation.
-/
theorem TCHAT_E_ordinary_chat_does_not_create_governance_authority
    (session : Session)
    (body : BrowserBody)
    (hAuthenticated : session.authenticated = true) :
    (admitOrdinaryChat session body).map
        (fun chat => chat.authority)
      =
    some noAuthority := by
  unfold admitOrdinaryChat
  rw [hAuthenticated]
  rfl

end ALLIS.ConversationalAdmission
