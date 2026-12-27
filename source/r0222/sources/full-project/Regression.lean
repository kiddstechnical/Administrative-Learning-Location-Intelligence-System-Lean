import ALLISConsolidated

/-! Q6 synthetic regression assertions. R15 is unchanged. No credentials,
production data, real adoption witnesses or measured performance are used. -/
namespace ALLIS.Q6
open ALLIS.ProductionClosure ALLIS.Computational
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private def s := Comprehensive.sampleState
private def r := Comprehensive.sampleRevision
private def w := Comprehensive.sampleWrite
private def cfg := Comprehensive.active s
private def admitted := Comprehensive.writeBelief s r w
private def re : GBIM.ReadEvidence :=
  ⟨r, cfg, w.qualification, ⟨false, true, true, false, false, false⟩, true, true, true⟩
private def g : Grant :=
  ⟨⟨"synthetic-release", "synthetic-request", "synthetic-payload", "synthetic-subject",
    "synthetic-recipient", "synthetic-purpose", "synthetic-runtime", 0, "memory.read", "summary"⟩,
    1, 3, true, true, true⟩
private def custody : Custody := ⟨true, true, false, false, false⟩
private def req : Request := ⟨g.scope, 1⟩
private def revoked : Comprehensive.State Unit Unit :=
  { admitted with gateway := { admitted.gateway with governance := System.step g admitted.gateway.governance .revoke } }
private def restored : Comprehensive.State Unit Unit :=
  { revoked with gateway := { revoked.gateway with governance := System.step g revoked.gateway.governance (.restoreDatabase true false) } }

-- Positive controls and one-variable mutations, using the same synthetic fixture.
theorem authority_positive : eligible g req custody = true := by decide

theorem authority_expired : eligible g { req with now := 3 } custody = false := by decide

theorem authority_consumed : eligible g req { custody with consumed := true } = false := by decide

theorem authority_revoked : eligible g req { custody with durableRevoked := true } = false := by decide

theorem belief_positive : admitted.belief.history = [r] := by decide

theorem belief_wrong_revision :
    (Comprehensive.writeBelief s { r with number := 1 }
      { w with bound := { r with number := 1 } }).belief.history = [] := by decide

theorem belief_wrong_predecessor :
    (Comprehensive.writeBelief s { r with predecessor := some "wrong" }
      { w with bound := { r with predecessor := some "wrong" } }).belief.history = [] := by decide

theorem belief_substituted_evidence :
    (Comprehensive.writeBelief s r { w with bound := { r with digest := "other" } }).belief.history = [] := by decide

theorem belief_stale_config :
    (Comprehensive.writeBelief s r { w with config := { cfg with epoch := cfg.epoch + 1 } }).belief.history = [] := by decide

theorem belief_missing_authority :
    (Comprehensive.writeBelief s r { w with writeAuthorized := false }).belief.history = [] := by decide

theorem belief_missing_qualification :
    (Comprehensive.writeBelief s r { w with qualification := { w.qualification with accuracyQualified := false } }).belief.history = [] := by decide

theorem belief_missing_permission :
    (Comprehensive.writeBelief s r { w with permissions := { w.permissions with persist := false } }).belief.history = [] := by decide

theorem belief_replay : (Comprehensive.writeBelief admitted r w).belief.history = [r] := by decide

theorem read_positive : Comprehensive.readBelief admitted re = some r := by decide

theorem read_missing_authority : Comprehensive.readBelief admitted { re with exactReadAuthorized := false } = none := by decide

theorem read_stale_config : Comprehensive.readBelief admitted { re with config := { cfg with epoch := cfg.epoch + 1 } } = none := by decide

private def retract : GBIM.Revision := { r with number := 1, predecessor := some r.digest, digest := "synthetic-retraction", disposition := .retracted }
private def retracted := Comprehensive.writeBelief admitted retract { w with bound := retract }

theorem retraction_retains_history : retracted.belief.history = [retract, r] := by decide

theorem retraction_not_read : Comprehensive.readBelief retracted { re with bound := retract } = none := by decide

theorem revoked_not_read : Comprehensive.readBelief revoked re = none := by decide

theorem restored_not_read : Comprehensive.readBelief restored re = none := by decide

theorem restored_durable_revocation : restored.gateway.governance.deployment.conversation.custody.durableRevoked = true := by decide

-- Reassert historical and prospective conditional counterexamples, not live tests.
theorem historical_terminal_totality_false : ¬ ALLIS.AuthorizedAdoption.TerminalTotality :=
  ALLIS.AuthorizedAdoption.P12C_09_terminal_totality_disproven

theorem disabled_dgm_not_global_freeze (p : DGM.Policy) (h : p.enabled = false) :
    ∃ t : Comprehensive.State Unit Unit,
      Comprehensive.Transition Unit Unit Unit Unit Unit p s t ∧ t ≠ s :=
  Comprehensive.disabled_dgm_does_not_freeze_composition p h

theorem dgm_missing_lean {p : DGM.Policy} {a b : DGM.State} {x : DGM.Proposal}
    {q : DGM.Qualification} (h : q.leanApproved = false) :
    ¬ Nonempty (DGM.AdoptionSuccess p a b x q) := DGM.missing_lean_denies h

theorem dgm_failed_connector {p : DGM.Policy} {a b : DGM.State} {x : DGM.Proposal}
    {q : DGM.Qualification} (i : Fin 3) (j : Fin 23) (h : q.connectorPassed i j = false) :
    ¬ Nonempty (DGM.AdoptionSuccess p a b x q) := DGM.failed_connector_denies i j h

-- Exact 2x2 identity matrix cannot be a single outer product. Its determinant
-- is 1, while any outer product has determinant zero. This refutes universal
-- rank-one representation, not compression at higher rank or ALLIS efficiency.
theorem identity_not_rank_one : ¬ ∃ a b c d : ℝ,
    a*c = 1 ∧ a*d = 0 ∧ b*c = 0 ∧ b*d = 1 := by
  rintro ⟨a,b,c,d,hac,had,hbc,hbd⟩
  have h : (a*c)*(b*d) = (a*d)*(b*c) := by ring
  rw [hac, hbd, had, hbc] at h
  norm_num at h

end ALLIS.Q6
