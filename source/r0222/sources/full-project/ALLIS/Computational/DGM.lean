import ALLIS.AuthorizedAdoption.T12DA
import ALLIS.ProductionClosure.System

/-! Prospective composition of bounded Step-12 authorized application with
R6/R7 deployment. No executable mutation, search algorithm or sandbox attestation
is supplied. A fixed external policy and genuine evidence are assumptions.
A successful relation is a specification, not an implementation of adoption. -/
namespace ALLIS.Computational.DGM
open ALLIS.AuthorizedAdoption ALLIS.ProductionClosure

structure Policy where
  enabled : Bool
  pinnedKey : PublicKey
  proofPolicyDigest : Digest
  benchmarkContract : String
  minimumScore : Nat
  grant : Grant

structure State where
  governance : System.State
  governed : GovernedState

structure Proposal where
  candidate : CandidateEnvelope
  authorization : AuthorizationEnvelope
  deployment : Cutover.DeploymentEvent

-- Indices model coverage only, not the actual connector identities or ordering.
structure Qualification where
  parent : Cutover.ConfigKey
  target : Cutover.ConfigKey
  envelopeDigest : Digest
  evaluationDigest : Digest
  proofPolicyDigest : Digest
  proofBundleDigest : Digest
  sandboxReceipt : String
  baselineBenchmark : String
  candidateBenchmark : String
  baselineScore : Nat
  candidateScore : Nat
  connectorPassed : Fin 3 → Fin 23 → Bool
  sandboxIsolated : Bool
  evidenceVerified : Bool
  releaseBindingVerified : Bool
  constitutionalPassed : Bool
  bbbPassed : Bool
  guardianPassed : Bool
  leanApproved : Bool
  hilbertsQualified : Bool
  gatewayConnected : Bool
  accuracyQualified : Bool
  noRegression : Bool

-- Conditions are required independently of the historical adoption witness.
-- Digest and score semantics, suite comparability and the actual source/release
-- mapping are external evidence, not consequences of these Boolean fields.
structure Qualified (policy : Policy) (s : State) (p : Proposal)
    (q : Qualification) : Prop where
  enabled : policy.enabled = true
  parentBound : q.parent = Cutover.key s.governance.deployment.config
  targetBound : q.target = Cutover.key p.deployment.next
  envelopeBound : q.envelopeDigest = Henv p.candidate
  evaluationBound : q.evaluationDigest = He p.candidate
  proofPolicyBound : q.proofPolicyDigest = policy.proofPolicyDigest
  proofPresent : q.proofBundleDigest ≠ ""
  sandboxPresent : q.sandboxReceipt ≠ ""
  baselineSuite : q.baselineBenchmark = policy.benchmarkContract
  candidateSuite : q.candidateBenchmark = policy.benchmarkContract
  nondecreasingScore : q.baselineScore ≤ q.candidateScore
  scoreFloor : policy.minimumScore ≤ q.candidateScore
  cascadePassed : ∀ i j, q.connectorPassed i j = true
  isolated : q.sandboxIsolated = true
  verified : q.evidenceVerified = true
  releaseBound : q.releaseBindingVerified = true
  constitutional : q.constitutionalPassed = true
  bbb : q.bbbPassed = true
  guardian : q.guardianPassed = true
  lean : q.leanApproved = true
  hilberts : q.hilbertsQualified = true
  gateway : q.gatewayConnected = true
  accuracy : q.accuracyQualified = true
  regression : q.noRegression = true
  forwardOnly : p.deployment.direction = .forward
  cutoverLean : p.deployment.readiness.leanSandboxApproved = true

-- Stronger than mere Mauth: the successful reservation must actually be the
-- resulting durable ledger, and the receipt must bind the adopted content.
-- No implication from historical Mauth to these added bridge conditions is claimed.
structure AdoptionSuccess (policy : Policy) (s t : State) (p : Proposal)
    (q : Qualification) where
  qualification : Qualified policy s p q
  run : AuthorizedApplicationSuccess .required p.candidate p.authorization
    s.governed p.deployment.now policy.pinnedKey
  governedBound : t.governed = run.resultingState
  spentBound : t.governed.spentLedger = run.reservedLedger
  contentBound : run.receipt.resultingTargetHash = Hc p.candidate
  cutover : Cutover.commitDeployment s.governance.deployment p.deployment.next
    p.deployment.direction p.deployment.permit p.deployment.readiness
    p.deployment.now = some t.governance.deployment
  systemBound : t.governance = System.step policy.grant s.governance (.deploy p.deployment)

-- Stuttering represents no adoption; it is not a decision algorithm.
inductive Transition (policy : Policy) : State → State → Prop where
  | hold (s : State) : Transition policy s s
  | adopt {s t : State} {p : Proposal} {q : Qualification} :
      AdoptionSuccess policy s t p q → Transition policy s t

inductive Evolution (policy : Policy) : State → State → Prop where
  | refl (s : State) : Evolution policy s s
  | extend {s t u : State} : Evolution policy s t → Transition policy t u → Evolution policy s u

theorem success_original_application {policy : Policy} {s t : State} {p : Proposal}
    {q : Qualification} (h : AdoptionSuccess policy s t p q) :
    Mauth .required p.candidate p.authorization s.governed p.deployment.now policy.pinnedKey :=
  ⟨h.run⟩

theorem success_target_safety {policy : Policy} {s t : State} {p : Proposal}
    {q : Qualification} (h : AdoptionSuccess policy s t p q) :
    Vcontain s.governed p.candidate.target ∧ Vallow p.candidate.target :=
  T12D_A_target_safety_expansion .required p.candidate p.authorization s.governed
    p.deployment.now policy.pinnedKey (success_original_application h)

theorem success_exact_content {policy : Policy} {s t : State} {p : Proposal}
    {q : Qualification} (h : AdoptionSuccess policy s t p q) :
    Hcurrent t.governed p.candidate.target = Hc p.candidate := by
  have hr := h.run.receiptValid
  unfold Rreceipt at hr
  have hb := hr.2.2.2.2.2.2.1
  rw [h.governedBound, ← hb]
  exact h.contentBound

theorem success_fresh {policy : Policy} {s t : State} {p : Proposal}
    {q : Qualification} (h : AdoptionSuccess policy s t p q) :
    Vonce p.authorization s.governed.spentLedger :=
  reserve_success_implies_fresh p.authorization s.governed.spentLedger h.run.reservedLedger
    h.run.reservationSucceeded

theorem success_spent_exact {policy : Policy} {s t : State} {p : Proposal}
    {q : Qualification} (h : AdoptionSuccess policy s t p q) (id : AuthorizationId) :
    t.governed.spentLedger id ↔ s.governed.spentLedger id ∨ id = p.authorization.authorizationId := by
  rw [h.spentBound]
  exact h.run.reservationSucceeded.2 id

theorem success_spends {policy : Policy} {s t : State} {p : Proposal}
    {q : Qualification} (h : AdoptionSuccess policy s t p q) :
    Sspent p.authorization t.governed.spentLedger :=
  (success_spent_exact h p.authorization.authorizationId).mpr (Or.inr rfl)

theorem success_epoch {policy : Policy} {s t : State} {p : Proposal}
    {q : Qualification} (h : AdoptionSuccess policy s t p q) :
    t.governance.deployment.config.storage.epoch = s.governance.deployment.config.storage.epoch + 1 :=
  Cutover.commit_new_epoch s.governance.deployment t.governance.deployment
    p.deployment.next p.deployment.direction p.deployment.permit p.deployment.readiness
    p.deployment.now h.cutover

theorem success_preserves_governance {policy : Policy} {s t : State} {p : Proposal}
    {q : Qualification} (h : AdoptionSuccess policy s t p q) :
    System.Preserves s.governance t.governance := by
  rw [h.systemBound]
  exact System.step_preserves policy.grant s.governance (.deploy p.deployment)

theorem success_clears_pending {policy : Policy} {s t : State} {p : Proposal}
    {q : Qualification} (h : AdoptionSuccess policy s t p q) :
    t.governance.deployment.conversation.pending = none ∧ t.governance.signing.pending = none := by
  constructor
  · exact Cutover.commit_clears_pending s.governance.deployment t.governance.deployment
      p.deployment.next p.deployment.direction p.deployment.permit p.deployment.readiness
      p.deployment.now h.cutover
  · rw [h.systemBound]
    simp [System.step, h.cutover]

theorem success_binds_evidence {policy : Policy} {s t : State} {p : Proposal}
    {q : Qualification} (h : AdoptionSuccess policy s t p q) :
    q.parent = Cutover.key s.governance.deployment.config ∧
    q.target = Cutover.key p.deployment.next ∧ q.envelopeDigest = Henv p.candidate ∧
    q.evaluationDigest = He p.candidate :=
  ⟨h.qualification.parentBound, h.qualification.targetBound,
    h.qualification.envelopeBound, h.qualification.evaluationBound⟩

theorem success_requires_lean {policy : Policy} {s t : State} {p : Proposal}
    {q : Qualification} (h : AdoptionSuccess policy s t p q) :
    q.leanApproved = true ∧ p.deployment.readiness.leanSandboxApproved = true :=
  ⟨h.qualification.lean, h.qualification.cutoverLean⟩

theorem success_requires_dependencies {policy : Policy} {s t : State} {p : Proposal}
    {q : Qualification} (h : AdoptionSuccess policy s t p q) :
    q.hilbertsQualified = true ∧ q.gatewayConnected = true ∧ q.accuracyQualified = true :=
  ⟨h.qualification.hilberts, h.qualification.gateway, h.qualification.accuracy⟩

theorem failed_connector_denies {policy : Policy} {s t : State} {p : Proposal}
    {q : Qualification} (i : Fin 3) (j : Fin 23) (hf : q.connectorPassed i j = false) :
    ¬ Nonempty (AdoptionSuccess policy s t p q) := by
  intro hn
  rcases hn with ⟨h⟩
  have hc := h.qualification.cascadePassed i j
  rw [hf] at hc
  cases hc

theorem missing_lean_denies {policy : Policy} {s t : State} {p : Proposal}
    {q : Qualification} (hf : q.leanApproved = false) :
    ¬ Nonempty (AdoptionSuccess policy s t p q) := by
  intro hn
  rcases hn with ⟨h⟩
  have hc := h.qualification.lean
  rw [hf] at hc
  cases hc

theorem lower_score_denies {policy : Policy} {s t : State} {p : Proposal}
    {q : Qualification} (hf : q.candidateScore < q.baselineScore) :
    ¬ Nonempty (AdoptionSuccess policy s t p q) := by
  intro hn
  rcases hn with ⟨h⟩
  exact (Nat.not_le.mpr hf) h.qualification.nondecreasingScore

theorem spent_denies_adoption {policy : Policy} {s t : State} {p : Proposal}
    {q : Qualification} (hs : Sspent p.authorization s.governed.spentLedger) :
    ¬ Nonempty (AdoptionSuccess policy s t p q) := by
  intro hn
  rcases hn with ⟨h⟩
  exact (prior_spent_precludes_freshness p.authorization s.governed.spentLedger hs) (success_fresh h)

theorem transition_preserves_spent {policy : Policy} {s t : State} (h : Transition policy s t)
    (id : AuthorizationId) : s.governed.spentLedger id → t.governed.spentLedger id := by
  cases h with
  | hold => exact fun hs => hs
  | adopt ha => exact fun hs => (success_spent_exact ha id).mpr (Or.inl hs)

theorem transition_preserves_governance {policy : Policy} {s t : State}
    (h : Transition policy s t) : System.Preserves s.governance t.governance := by
  cases h with
  | hold => exact System.preserves_refl _
  | adopt ha => exact success_preserves_governance ha

theorem evolution_preserves_spent {policy : Policy} {s t : State} (h : Evolution policy s t)
    (id : AuthorizationId) : s.governed.spentLedger id → t.governed.spentLedger id := by
  induction h with
  | refl => exact fun hs => hs
  | extend _ hn ih => exact fun hs => transition_preserves_spent hn id (ih hs)

theorem evolution_preserves_governance {policy : Policy} {s t : State} (h : Evolution policy s t) :
    System.Preserves s.governance t.governance := by
  induction h with
  | refl => exact System.preserves_refl _
  | extend _ hn ih => exact System.preserves_trans _ _ _ ih (transition_preserves_governance hn)

theorem evolution_no_reuse {policy : Policy} {s t u : State} {p p' : Proposal}
    {q q' : Qualification} (h : AdoptionSuccess policy s t p q)
    (he : Evolution policy t u) (same : p'.authorization.authorizationId = p.authorization.authorizationId)
    (v : State) : ¬ Nonempty (AdoptionSuccess policy u v p' q') := by
  apply spent_denies_adoption
  unfold Sspent
  rw [same]
  exact evolution_preserves_spent he p.authorization.authorizationId (success_spends h)

theorem disabled_transition_stutters {policy : Policy} {s t : State}
    (hd : policy.enabled = false) (h : Transition policy s t) : t = s := by
  cases h with
  | hold => rfl
  | adopt ha =>
    have hc := ha.qualification.enabled
    rw [hd] at hc
    cases hc

theorem disabled_evolution_stutters {policy : Policy} {s t : State}
    (hd : policy.enabled = false) (h : Evolution policy s t) : t = s := by
  induction h with
  | refl => rfl
  | extend _ hn ih => exact (disabled_transition_stutters hd hn).trans ih

end ALLIS.Computational.DGM
