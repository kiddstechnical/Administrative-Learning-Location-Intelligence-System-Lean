import ALLIS.AuthorizedAdoption.AuthorizationPredicates

namespace ALLIS.AuthorizedAdoption

theorem vtime_implies_expiry_after_issue
    (a : AuthorizationEnvelope)
    (currentEpoch : Nat)
    (h : Vtime a currentEpoch) :
    a.expiresAt > a.issuedAt := by
  exact h.1

theorem vtime_implies_not_before_issue
    (a : AuthorizationEnvelope)
    (currentEpoch : Nat)
    (h : Vtime a currentEpoch) :
    a.issuedAt ≤ currentEpoch := by
  exact h.2.1

theorem vtime_implies_not_after_expiry
    (a : AuthorizationEnvelope)
    (currentEpoch : Nat)
    (h : Vtime a currentEpoch) :
    currentEpoch ≤ a.expiresAt := by
  exact h.2.2

theorem vevalbody_implies_source_binding
    (c : CandidateEnvelope)
    (h : Vevalbody c) :
    Vsource c := by
  exact h.1

theorem vevalbody_implies_compile_success
    (c : CandidateEnvelope)
    (h : Vevalbody c) :
    Vcompile c := by
  exact h.2.1

theorem vevalbody_implies_benchmark_success
    (c : CandidateEnvelope)
    (h : Vevalbody c) :
    Vbenchmark c := by
  exact h.2.2

theorem required_envelope_implies_binding
    (c : CandidateEnvelope)
    (a : AuthorizationEnvelope)
    (h :
      VenvelopeRequirement
        EnvelopeRequirement.required
        c
        a) :
    Venvelope c a := by
  exact h

end ALLIS.AuthorizedAdoption
