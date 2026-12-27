import ALLIS.Computational.DualCortex
import ALLIS.ProductionClosure.System

/-! Prospective single-interaction serialized lifecycle. Nine historical top-level
fields are represented by typed context and opaque references, not a JSON schema
or a claim of current gateway correspondence. Reference integrity, authentication,
evaluation correctness, emission policy and atomic durable terminal state are
external assumptions. The R2 memory-read grant is not an emission grant. -/
namespace ALLIS.Computational.GatewayLifecycle
open ALLIS.ProductionClosure
open CognitiveComposition DualCortex

structure Binding where
  interaction : InteractionKey
  packetId : String
  payloadDigest : String
  deriving DecidableEq, Repr

-- The eight non-cognitive top-level fields of the historical stage request.
structure Envelope where
  requestContext : InteractionKey
  intentAssessment : String
  retrievalEvidence : String
  spatialTemporalContext : String
  routingDecisions : String
  riskAndPolicy : String
  identityMode : String
  metadata : String
  deriving DecidableEq, Repr

structure Proposal (A B C L R : Type) where
  binding : Binding
  envelope : Envelope
  inputs : Inputs A B C
  stages : EvidenceSet
  assembly : AssemblyEvidence
  inputPacketRef : String
  paths : PairOutput L R
  leftEvidence : PathEvidence .left
  rightEvidence : PathEvidence .right
  rejoinEvidence : RejoinEvidence
  stageAuthorized : Bool
  envelopeVerified : Bool

structure Ticket (L R : Type) where
  binding : Binding
  envelope : Envelope
  cognitiveStages : Joined L R

structure Evaluation where
  binding : Binding
  resultRef : String
  deriving DecidableEq, Repr

structure EvaluationEvidence where
  receipt : Evaluation
  evaluatorVerified : Bool
  resultVerified : Bool
  policyPassed : Bool

structure EmissionEvidence where
  receipt : Evaluation
  independentlyAuthorized : Bool
  outputReferenceVerified : Bool

inductive Slot (L R : Type) where
  | empty
  | staged (t : Ticket L R)
  | evaluated (t : Ticket L R) (v : Evaluation)
  | closed

structure State (L R : Type) where
  governance : System.State
  slot : Slot L R

-- Existing governance revocation is a veto, not a grant of emission authority.
def live (s : System.State) (b : Binding) : Bool :=
  decide (b.interaction.config = Cutover.key s.deployment.config) &&
  !s.deployment.conversation.custody.databaseRevoked &&
  !s.deployment.conversation.custody.durableRevoked

def stageGate {A B C L R : Type} (s : System.State) (p : Proposal A B C L R) : Bool :=
  live s p.binding && decide (p.envelope.requestContext = p.binding.interaction) &&
    p.stageAuthorized && p.envelopeVerified

def prepare {A B C L R : Type} (s : System.State) (p : Proposal A B C L R) : Option (Ticket L R) :=
  if stageGate s p then
    match rejoin (Cutover.key s.deployment.config) p.binding.interaction p.inputs p.stages
      p.assembly p.inputPacketRef p.paths p.leftEvidence p.rightEvidence p.rejoinEvidence with
    | none => none
    | some j => some ⟨p.binding, p.envelope, j⟩
  else none

def evaluationGate {L R : Type} (s : System.State) (t : Ticket L R) (e : EvaluationEvidence) : Bool :=
  live s t.binding && decide (e.receipt.binding = t.binding) &&
    e.evaluatorVerified && e.resultVerified && e.policyPassed

def emissionGate {L R : Type} (s : System.State) (t : Ticket L R) (v : Evaluation)
    (e : EmissionEvidence) : Bool :=
  live s t.binding && decide (v.binding = t.binding) && decide (e.receipt = v) &&
    e.independentlyAuthorized && e.outputReferenceVerified

-- Output is the bound evaluation reference, not an actual synthesized LLM packet.
def emit {L R : Type} (s : State L R) (e : EmissionEvidence) : Option Evaluation :=
  match s.slot with
  | .evaluated t v => if emissionGate s.governance t v e then some v else none
  | _ => none

inductive Event (A B C L R : Type) where
  | stage (p : Proposal A B C L R)
  | evaluate (e : EvaluationEvidence)
  | emit (e : EmissionEvidence)
  | governance (e : System.Event)

-- Deliberately conservative: even an unsuccessful deployment attempt closes the
-- lifecycle. Revocation and recovery also close it. Other governance events
-- retain the slot and delegate the actual governance transition to R7R1.
def invalidates : System.Event → Bool
  | .deploy _ | .revoke | .restoreDatabase _ _ => true
  | _ => false

def step {A B C L R : Type} (g : Grant) (s : State L R) : Event A B C L R → State L R
  | .stage p =>
    match s.slot with
    | .empty => match prepare s.governance p with
      | some t => { s with slot := .staged t }
      | none => s
    | _ => s
  | .evaluate e =>
    match s.slot with
    | .staged t => if evaluationGate s.governance t e then
        { s with slot := .evaluated t e.receipt } else { s with slot := .closed }
    | _ => s
  | .emit _ => { s with slot := .closed }
  | .governance e => ⟨System.step g s.governance e, if invalidates e then .closed else s.slot⟩

def output {A B C L R : Type} (s : State L R) : Event A B C L R → Option Evaluation
  | .emit e => emit s e
  | _ => none

def trace {A B C L R : Type} (g : Grant) (s : State L R) : List (Event A B C L R) → State L R
  | [] => s
  | e :: es => trace g (step g s e) es

theorem prepare_requires_rejoin {A B C L R : Type} (s : System.State) (p : Proposal A B C L R)
    (t : Ticket L R) (h : prepare s p = some t) :
    stageGate s p = true ∧ ∃ j : Joined L R,
      rejoin (Cutover.key s.deployment.config) p.binding.interaction p.inputs p.stages
        p.assembly p.inputPacketRef p.paths p.leftEvidence p.rightEvidence p.rejoinEvidence = some j ∧
      t = ⟨p.binding, p.envelope, j⟩ := by
  by_cases hg : stageGate s p = true
  · cases hj : rejoin (Cutover.key s.deployment.config) p.binding.interaction p.inputs p.stages
        p.assembly p.inputPacketRef p.paths p.leftEvidence p.rightEvidence p.rejoinEvidence with
    | none => simp [prepare, hg, hj] at h
    | some j =>
      have ht : (⟨p.binding, p.envelope, j⟩ : Ticket L R) = t := by
        simpa [prepare, hg, hj] using h
      exact ⟨hg, j, rfl, ht.symm⟩
  · simp [prepare, hg] at h

theorem prepare_exact_identity {A B C L R : Type} (s : System.State) (p : Proposal A B C L R)
    (t : Ticket L R) (h : prepare s p = some t) :
    t.binding = p.binding ∧ t.envelope = p.envelope ∧
    t.cognitiveStages.interaction = p.binding.interaction := by
  obtain ⟨_, j, hj, ht⟩ := prepare_requires_rejoin s p t h
  have hi := (joined_exact_paths (Cutover.key s.deployment.config) p.binding.interaction p.inputs
    p.stages p.assembly p.inputPacketRef p.paths p.leftEvidence p.rightEvidence p.rejoinEvidence j hj).1
  rw [ht]
  exact ⟨rfl, rfl, hi⟩

theorem wrong_context_denied {A B C L R : Type} (s : System.State) (p : Proposal A B C L R)
    (h : p.envelope.requestContext ≠ p.binding.interaction) : prepare s p = none := by
  simp [prepare, stageGate, h]

theorem missing_stage_authority_denied {A B C L R : Type} (s : System.State) (p : Proposal A B C L R)
    (h : p.stageAuthorized = false) : prepare s p = none := by
  simp [prepare, stageGate, h]

theorem evaluation_exact_binding {L R : Type} (s : System.State) (t : Ticket L R)
    (e : EvaluationEvidence) (h : evaluationGate s t e = true) : e.receipt.binding = t.binding := by
  simp only [evaluationGate, Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.1.2

theorem evaluated_requires_policy {L R : Type} (s : System.State) (t : Ticket L R)
    (e : EvaluationEvidence) (h : evaluationGate s t e = true) : e.policyPassed = true := by
  simp only [evaluationGate, Bool.and_eq_true] at h
  exact h.2

theorem emit_requires_evaluation {L R : Type} (s : State L R) (e : EmissionEvidence) (v : Evaluation)
    (h : emit s e = some v) : ∃ t : Ticket L R, s.slot = .evaluated t v ∧
      emissionGate s.governance t v e = true := by
  cases hs : s.slot with
  | empty => simp [emit, hs] at h
  | staged t => simp [emit, hs] at h
  | closed => simp [emit, hs] at h
  | evaluated t w =>
    by_cases hg : emissionGate s.governance t w e = true
    · have hv : w = v := by simpa [emit, hs, hg] using h
      subst v
      exact ⟨t, rfl, hg⟩
    · simp [emit, hs, hg] at h

theorem emission_exact_receipt {L R : Type} (s : System.State) (t : Ticket L R) (v : Evaluation)
    (e : EmissionEvidence) (h : emissionGate s t v e = true) :
    v.binding = t.binding ∧ e.receipt = v ∧ e.independentlyAuthorized = true := by
  simp only [emissionGate, Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.2, of_decide_eq_true h.1.1.2, h.1.2⟩

theorem missing_emission_authority_denied {L R : Type} (s : State L R) (e : EmissionEvidence)
    (h : e.independentlyAuthorized = false) : emit s e = none := by
  cases hs : s.slot <;> simp [emit, hs, emissionGate, h]

theorem stale_evaluation_denied {L R : Type} (s : System.State) (t : Ticket L R)
    (e : EvaluationEvidence) (h : t.binding.interaction.config ≠ Cutover.key s.deployment.config) :
    evaluationGate s t e = false := by
  simp [evaluationGate, live, h]

theorem revoked_emission_denied {L R : Type} (s : State L R) (e : EmissionEvidence)
    (h : s.governance.deployment.conversation.custody.durableRevoked = true) : emit s e = none := by
  cases hs : s.slot <;> simp [emit, hs, emissionGate, live, h]

theorem emit_attempt_closes {A B C L R : Type} (g : Grant) (s : State L R) (e : EmissionEvidence) :
    (step g s (.emit e : Event A B C L R)).slot = .closed := rfl

theorem invalidation_closes {A B C L R : Type} (g : Grant) (s : State L R) (e : System.Event)
    (h : invalidates e = true) : (step g s (.governance e : Event A B C L R)).slot = .closed := by
  simp [step, h]

theorem closed_step {A B C L R : Type} (g : Grant) (s : State L R) (e : Event A B C L R)
    (h : s.slot = .closed) : (step g s e).slot = .closed := by
  cases e with
  | stage p => simp [step, h]
  | evaluate v => simp [step, h]
  | emit v => rfl
  | governance v => simp [step, h]

theorem closed_trace {A B C L R : Type} (g : Grant) (s : State L R) (es : List (Event A B C L R))
    (h : s.slot = .closed) : (trace g s es).slot = .closed := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih =>
    change (trace g (step g s e) es).slot = .closed
    exact ih (step g s e) (closed_step g s e h)

theorem closed_no_output {A B C L R : Type} (s : State L R) (e : Event A B C L R)
    (h : s.slot = .closed) : output s e = none := by
  cases e <;> simp [output, emit, h]

theorem no_repeat_after_emit {A B C L R : Type} (g : Grant) (s : State L R)
    (e : EmissionEvidence) (es : List (Event A B C L R)) (later : Event A B C L R) :
    output (trace g (step g s (.emit e : Event A B C L R)) es) later = none := by
  exact closed_no_output _ later (closed_trace g _ es (emit_attempt_closes (A := A) (B := B) (C := C) g s e))

theorem governance_delegated {A B C L R : Type} (g : Grant) (s : State L R) (e : System.Event) :
    (step g s (.governance e : Event A B C L R)).governance = System.step g s.governance e := rfl

theorem stage_from_empty {A B C L R : Type} (g : Grant) (s : State L R)
    (p : Proposal A B C L R) (t : Ticket L R) (hs : s.slot = .empty)
    (hp : prepare s.governance p = some t) :
    (step g s (.stage p)).slot = .staged t := by
  simp [step, hs, hp]

theorem evaluate_from_staged {A B C L R : Type} (g : Grant) (s : State L R)
    (t : Ticket L R) (e : EvaluationEvidence) (hs : s.slot = .staged t)
    (he : evaluationGate s.governance t e = true) :
    (step g s (.evaluate e : Event A B C L R)).slot = .evaluated t e.receipt := by
  simp [step, hs, he]

theorem failed_evaluation_closes {A B C L R : Type} (g : Grant) (s : State L R)
    (t : Ticket L R) (e : EvaluationEvidence) (hs : s.slot = .staged t)
    (he : evaluationGate s.governance t e = false) :
    (step g s (.evaluate e : Event A B C L R)).slot = .closed := by
  simp [step, hs, he]

theorem emitted_live_and_authorized {L R : Type} (s : State L R) (e : EmissionEvidence)
    (v : Evaluation) (h : emit s e = some v) :
    live s.governance v.binding = true ∧ e.receipt = v ∧ e.independentlyAuthorized = true := by
  obtain ⟨t, _, hg⟩ := emit_requires_evaluation s e v h
  have he := emission_exact_receipt s.governance t v e hg
  simp only [emissionGate, Bool.and_eq_true] at hg
  rw [he.1]
  exact ⟨hg.1.1.1.1, he.2.1, he.2.2⟩

end ALLIS.Computational.GatewayLifecycle
