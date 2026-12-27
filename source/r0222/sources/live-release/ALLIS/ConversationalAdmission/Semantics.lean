import ALLIS.ConversationalAdmission.Types

namespace ALLIS.ConversationalAdmission

/--
Ordinary conversational admission begins with no governance authority and no
H_people SECRET disclosure authority.
-/
def noAuthority : AuthorityState :=
  {
    issued := false
    claimed := false
    consumed := false
    adopted := false
    governedMutationAuthorized := false
    secretDisclosureAuthorized := false
  }

/--
Bounded conversational admission semantics.

If the server-side session is authenticated, trusted identity and any
pre-existing canonical scalar identifier are derived from that session.

Browser-supplied claimed identity fields are deliberately ignored.

If the server-side session is not authenticated, no chat is admitted.
-/
def admitOrdinaryChat
    (session : Session)
    (body : BrowserBody) :
    Option AdmittedChat :=
  if session.authenticated then
    some
      {
        message := body.message
        authenticatedUser := session.identity
        canonicalUserId := session.canonicalUserId
        authority := noAuthority
      }
  else
    none

theorem unauthenticated_request_not_admitted
    (session : Session)
    (body : BrowserBody)
    (h : session.authenticated = false) :
    admitOrdinaryChat session body = none := by
  simp [admitOrdinaryChat, h]

end ALLIS.ConversationalAdmission
