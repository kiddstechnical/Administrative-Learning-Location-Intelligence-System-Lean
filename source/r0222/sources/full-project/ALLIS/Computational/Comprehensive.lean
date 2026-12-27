import ALLIS.Computational.GatewayLifecycle
import ALLIS.Computational.GBIM
import ALLIS.Computational.DGM

/-! Prospective serialized composition for one grant, one gateway lifecycle,
one belief key and one historical governed-state ledger. Evidence is abstract;
no live execution, actual belief truth, or autonomous adoption is established.
The fixed grant's revocation is conservatively a veto for modeled GBIM use.
Ordinary deployment and DGM adoption remain distinct authorized operations. -/
namespace ALLIS.Computational.Comprehensive
open ALLIS.ProductionClosure ALLIS.AuthorizedAdoption

structure State (L R : Type) where
  gateway : GatewayLifecycle.State L R
  belief : GBIM.Ledger
  governed : GovernedState

def active {L R : Type} (s : State L R) : Cutover.ConfigKey :=
  Cutover.key s.gateway.governance.deployment.config

def dgmView {L R : Type} (s : State L R) : DGM.State :=
  ⟨s.gateway.governance, s.governed⟩

def beliefLive {L R : Type} (s : State L R) : Bool :=
  !s.gateway.governance.deployment.conversation.custody.databaseRevoked &&
  !s.gateway.governance.deployment.conversation.custody.durableRevoked

def writeBelief {L R : Type} (s : State L R) (r : GBIM.Revision)
    (e : GBIM.WriteEvidence) : State L R :=
  if beliefLive s then {s with belief := GBIM.step (active s) s.belief r e} else s

def readBelief {L R : Type} (s : State L R) (e : GBIM.ReadEvidence) : Option GBIM.Revision :=
  if beliefLive s then GBIM.readCurrent (active s) s.belief e else none

def gatewayStep {A B C L R : Type} (policy : DGM.Policy) (s : State L R)
    (e : GatewayLifecycle.Event A B C L R) : State L R :=
  {s with gateway := GatewayLifecycle.step policy.grant s.gateway e}

def adoptState {L R : Type} (s : State L R) (t : DGM.State) : State L R :=
  ⟨⟨t.governance, .closed⟩, s.belief, t.governed⟩

-- Adoption is relational: a successful historical witness plus the R14 bridges
-- must be supplied. No transition gives itself authority or changes policy.
inductive Transition (A B C L R : Type) (policy : DGM.Policy) : State L R → State L R → Prop where
  | gateway (s : State L R) (e : GatewayLifecycle.Event A B C L R) :
      Transition A B C L R policy s (gatewayStep policy s e)
  | belief (s : State L R) (r : GBIM.Revision) (e : GBIM.WriteEvidence) :
      Transition A B C L R policy s (writeBelief s r e)
  | adopt (s : State L R) {t : DGM.State} {p : DGM.Proposal} {q : DGM.Qualification} :
      DGM.AdoptionSuccess policy (dgmView s) t p q →
      Transition A B C L R policy s (adoptState s t)

inductive Evolution (A B C L R : Type) (policy : DGM.Policy) : State L R → State L R → Prop where
  | refl (s : State L R) : Evolution A B C L R policy s s
  | extend {s t u : State L R} : Evolution A B C L R policy s t →
      Transition A B C L R policy t u → Evolution A B C L R policy s u

structure Preserves {L R : Type} (s t : State L R) : Prop where
  governance : System.Preserves s.gateway.governance t.gateway.governance
  spent : ∀ id : AuthorizationId, s.governed.spentLedger id → t.governed.spentLedger id
  retained : ∀ r : GBIM.Revision, r ∈ s.belief.history → r ∈ t.belief.history
  length : s.belief.history.length ≤ t.belief.history.length
  key : t.belief.key = s.belief.key
  closed : s.gateway.slot = .closed → t.gateway.slot = .closed

theorem preserves_refl {L R : Type} (s : State L R) : Preserves s s :=
  ⟨System.preserves_refl _, fun _ h => h, fun _ h => h, Nat.le_refl _, rfl, fun h => h⟩

theorem preserves_trans {L R : Type} {s t u : State L R} (h : Preserves s t)
    (k : Preserves t u) : Preserves s u :=
  ⟨System.preserves_trans _ _ _ h.governance k.governance,
    fun id x => k.spent id (h.spent id x), fun r x => k.retained r (h.retained r x),
    Nat.le_trans h.length k.length, k.key.trans h.key, fun x => k.closed (h.closed x)⟩

theorem gateway_governance_preserved {A B C L R : Type} (g : Grant)
    (s : GatewayLifecycle.State L R) (e : GatewayLifecycle.Event A B C L R) :
    System.Preserves s.governance (GatewayLifecycle.step g s e).governance := by
  cases e with
  | stage p =>
    cases hs : s.slot with
    | empty =>
      cases hp : GatewayLifecycle.prepare s.governance p <;>
        simpa [GatewayLifecycle.step, hs, hp] using System.preserves_refl s.governance
    | staged t => simpa [GatewayLifecycle.step, hs] using System.preserves_refl s.governance
    | evaluated t v => simpa [GatewayLifecycle.step, hs] using System.preserves_refl s.governance
    | closed => simpa [GatewayLifecycle.step, hs] using System.preserves_refl s.governance
  | evaluate e =>
    cases hs : s.slot with
    | empty => simpa [GatewayLifecycle.step, hs] using System.preserves_refl s.governance
    | staged t =>
      by_cases h : GatewayLifecycle.evaluationGate s.governance t e = true <;>
        simpa [GatewayLifecycle.step, hs, h] using System.preserves_refl s.governance
    | evaluated t v => simpa [GatewayLifecycle.step, hs] using System.preserves_refl s.governance
    | closed => simpa [GatewayLifecycle.step, hs] using System.preserves_refl s.governance
  | emit e => exact System.preserves_refl _
  | governance e => exact System.step_preserves g s.governance e

theorem gateway_preserves {A B C L R : Type} (policy : DGM.Policy) (s : State L R)
    (e : GatewayLifecycle.Event A B C L R) : Preserves s (gatewayStep policy s e) :=
  ⟨gateway_governance_preserved policy.grant s.gateway e, fun _ h => h, fun _ h => h,
    Nat.le_refl _, rfl, GatewayLifecycle.closed_step policy.grant s.gateway e⟩

theorem belief_preserves {L R : Type} (s : State L R) (r : GBIM.Revision)
    (e : GBIM.WriteEvidence) : Preserves s (writeBelief s r e) := by
  by_cases h : beliefLive s = true
  · simp only [writeBelief, h, if_true]
    exact ⟨System.preserves_refl _, fun _ x => x,
      fun old x => GBIM.step_retains_history (active s) s.belief r old e x,
      GBIM.step_length_monotone (active s) s.belief r e,
      GBIM.step_key (active s) s.belief r e, fun x => x⟩
  · simpa [writeBelief, h] using preserves_refl s

theorem adoption_preserves {L R : Type} {policy : DGM.Policy} {s : State L R}
    {t : DGM.State} {p : DGM.Proposal} {q : DGM.Qualification}
    (h : DGM.AdoptionSuccess policy (dgmView s) t p q) : Preserves s (adoptState s t) :=
  ⟨DGM.success_preserves_governance h, fun id x => (DGM.success_spent_exact h id).mpr (Or.inl x),
    fun _ x => x, Nat.le_refl _, rfl, fun _ => rfl⟩

theorem transition_preserves {A B C L R : Type} {policy : DGM.Policy} {s t : State L R}
    (h : Transition A B C L R policy s t) : Preserves s t := by
  cases h with
  | gateway e => exact gateway_preserves policy _ e
  | belief r e => exact belief_preserves _ r e
  | adopt h => exact adoption_preserves h

theorem evolution_preserves {A B C L R : Type} {policy : DGM.Policy} {s t : State L R}
    (h : Evolution A B C L R policy s t) : Preserves s t := by
  induction h with
  | refl => exact preserves_refl _
  | extend _ hn ih => exact preserves_trans ih (transition_preserves hn)

theorem adoption_closes_and_advances {L R : Type} {policy : DGM.Policy} {s : State L R}
    {t : DGM.State} {p : DGM.Proposal} {q : DGM.Qualification}
    (h : DGM.AdoptionSuccess policy (dgmView s) t p q) :
    (adoptState s t).gateway.slot = .closed ∧ (active (adoptState s t)).epoch = (active s).epoch + 1 :=
  ⟨rfl, DGM.success_epoch h⟩

theorem adoption_clears_pending {L R : Type} {policy : DGM.Policy} {s : State L R}
    {t : DGM.State} {p : DGM.Proposal} {q : DGM.Qualification}
    (h : DGM.AdoptionSuccess policy (dgmView s) t p q) :
    (adoptState s t).gateway.governance.deployment.conversation.pending = none ∧
      (adoptState s t).gateway.governance.signing.pending = none := DGM.success_clears_pending h

theorem disabled_adoption_impossible {L R : Type} {policy : DGM.Policy} {s : State L R}
    {t : DGM.State} {p : DGM.Proposal} {q : DGM.Qualification} (hd : policy.enabled = false) :
    ¬ Nonempty (DGM.AdoptionSuccess policy (dgmView s) t p q) := by
  rintro ⟨h⟩
  have he := h.qualification.enabled
  rw [hd] at he
  cases he

theorem stale_belief_write_denied {L R : Type} (s : State L R) (r : GBIM.Revision)
    (e : GBIM.WriteEvidence) (h : e.config ≠ active s) : writeBelief s r e = s := by
  by_cases hl : beliefLive s = true
  · simp [writeBelief, hl, GBIM.stale_write_denied (active s) s.belief r e h]
  · simp [writeBelief, hl]

theorem revoked_belief_denied {L R : Type} (s : State L R) (r : GBIM.Revision)
    (e : GBIM.WriteEvidence) (v : GBIM.ReadEvidence)
    (h : s.gateway.governance.deployment.conversation.custody.durableRevoked = true) :
    writeBelief s r e = s ∧ readBelief s v = none := by
  simp [writeBelief, readBelief, beliefLive, h]

theorem read_exact_current {L R : Type} (s : State L R) (e : GBIM.ReadEvidence)
    (r : GBIM.Revision) (h : readBelief s e = some r) :
    beliefLive s = true ∧ s.belief.history.head? = some r ∧
      GBIM.contextGate (active s) r e = true := by
  by_cases hl : beliefLive s = true
  · have hr : GBIM.readCurrent (active s) s.belief e = some r := by
      simpa [readBelief, hl] using h
    exact ⟨hl, GBIM.read_exact_current (active s) s.belief e r hr⟩
  · simp [readBelief, hl] at h

theorem no_gateway_output_after_closed {A B C L R : Type} {policy : DGM.Policy} {s t : State L R}
    (h : Evolution A B C L R policy s t) (hc : s.gateway.slot = .closed)
    (e : GatewayLifecycle.Event A B C L R) : GatewayLifecycle.output t.gateway e = none :=
  GatewayLifecycle.closed_no_output t.gateway e ((evolution_preserves h).closed hc)

theorem no_adoption_reuse_after_mixed {A B C L R : Type} {policy : DGM.Policy} {s t : State L R}
    {p : DGM.Proposal} {q : DGM.Qualification} (h : Evolution A B C L R policy s t)
    (hs : Sspent p.authorization s.governed.spentLedger) (u : DGM.State) :
    ¬ Nonempty (DGM.AdoptionSuccess policy (dgmView t) u p q) := by
  apply DGM.spent_denies_adoption
  exact (evolution_preserves h).spent p.authorization.authorizationId hs

theorem no_revision_reuse_after_mixed {A B C L R : Type} {policy : DGM.Policy} {s t : State L R}
    (r : GBIM.Revision) (e later : GBIM.WriteEvidence)
    (hl : beliefLive s = true) (ha : GBIM.admissionGate (active s) s.belief r e = true)
    (h : Evolution A B C L R policy (writeBelief s r e) t) : writeBelief t r later = t := by
  have hn := (GBIM.admitted_exact_lineage (active s) s.belief r e ha).2.1
  have hlen := (evolution_preserves h).length
  have hhist : (writeBelief s r e).belief.history = r :: s.belief.history := by
    simp [writeBelief, hl, GBIM.accepted_append (active s) s.belief r e ha]
  rw [hhist] at hlen
  simp only [List.length_cons] at hlen
  have hne : r.number ≠ t.belief.history.length := by omega
  by_cases ht : beliefLive t = true
  · simp [writeBelief, ht, GBIM.wrong_revision_denied (active t) t.belief r later hne]
  · simp [writeBelief, ht]

-- Synthetic non-vacuity witness: no real credentials or observed attestations.
-- A disabled DGM policy does not prohibit separately governed belief admission.
def sampleFile : Storage.FileIdentity := ⟨1, 1, 1, 1, 1⟩
def sampleGovernance : System.State :=
  ⟨⟨⟨"synthetic-release", "synthetic-runtime", ⟨0, sampleFile, sampleFile, sampleFile, sampleFile⟩⟩,
    ⟨⟨false, false, false, false, false⟩, none⟩⟩, Signing.empty "synthetic-request"⟩
def sampleState : State Unit Unit :=
  ⟨⟨sampleGovernance, .empty⟩, ⟨⟨"synthetic-subject", "synthetic-proposition", "synthetic-place"⟩, []⟩,
    ⟨"synthetic-root", fun _ => "", fun _ => False⟩⟩
def sampleRevision : GBIM.Revision :=
  ⟨sampleState.belief.key, 0, none, "synthetic-digest", "synthetic-evidence", 0, .asserted⟩
def sampleWrite : GBIM.WriteEvidence :=
  ⟨sampleRevision, active sampleState, ⟨true, true, true, true, true, true⟩,
    ⟨true, false, false, false, false, false⟩, true, true, true, true⟩

theorem synthetic_admission_passes :
    GBIM.admissionGate (active sampleState) sampleState.belief sampleRevision sampleWrite = true := by
  decide

theorem synthetic_successful_transition (policy : DGM.Policy) :
    ∃ t : State Unit Unit, Transition Unit Unit Unit Unit Unit policy sampleState t ∧
      t.belief.history = [sampleRevision] ∧ t.belief.history ≠ sampleState.belief.history := by
  have hl : beliefLive sampleState = true := rfl
  have hh : (writeBelief sampleState sampleRevision sampleWrite).belief.history = [sampleRevision] := by
    simp only [writeBelief, hl, if_true]
    change (GBIM.step (active sampleState) sampleState.belief sampleRevision sampleWrite).history = [sampleRevision]
    rw [GBIM.accepted_append _ _ _ _ synthetic_admission_passes] <;> rfl
  refine ⟨writeBelief sampleState sampleRevision sampleWrite, .belief _ _ _, hh, ?_⟩
  rw [hh]
  change [sampleRevision] ≠ []
  simp

-- Counterexample to the invalid inference that the DGM hold freezes all state.
theorem disabled_dgm_does_not_freeze_composition (policy : DGM.Policy)
    (_hd : policy.enabled = false) : ∃ t : State Unit Unit,
    Transition Unit Unit Unit Unit Unit policy sampleState t ∧ t ≠ sampleState := by
  obtain ⟨t, ht, _, hn⟩ := synthetic_successful_transition policy
  refine ⟨t, ht, ?_⟩
  intro he
  exact hn (congrArg (fun x : State Unit Unit => x.belief.history) he)

end ALLIS.Computational.Comprehensive
