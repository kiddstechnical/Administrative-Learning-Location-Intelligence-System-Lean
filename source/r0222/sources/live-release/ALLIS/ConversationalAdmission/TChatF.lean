import ALLIS.ConversationalAdmission.Semantics

namespace ALLIS.ConversationalAdmission

/--
TCHAT-F

Successful ordinary conversational admission alone does not authorize
H_people SECRET disclosure.
-/
theorem TCHAT_F_ordinary_chat_does_not_authorize_hpeople_secret_disclosure
    (session : Session)
    (body : BrowserBody)
    (hAuthenticated : session.authenticated = true) :
    (admitOrdinaryChat session body).map
        (fun chat => chat.authority.secretDisclosureAuthorized)
      =
    some false := by
  unfold admitOrdinaryChat
  rw [hAuthenticated]
  rfl

end ALLIS.ConversationalAdmission
