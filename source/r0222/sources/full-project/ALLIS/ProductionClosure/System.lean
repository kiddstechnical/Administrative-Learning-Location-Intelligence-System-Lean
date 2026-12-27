import ALLIS.ProductionClosure.Cutover
import ALLIS.ProductionClosure.Signing

/-! One fixed grant and one signing-request custody instance. Serialized abstract
transitions. Observations and verification booleans are trusted. Not a proof of
cryptography, global multi-request isolation, concurrent SQL, or live execution.
Signing does not issue a MAR or confer execution authority in this model. -/
namespace ALLIS.ProductionClosure.System
open ALLIS.ProductionClosure

structure State where
  deployment : Cutover.State
  signing : Signing.State

-- Cross-component identity agreement, not a proof of the complete issuer binding.
def signBinding (g : Grant) (s : State) (p : Signing.Snapshot) : Bool :=
  decide (p.binding.requestId = g.scope.requestId) &&
  decide (p.binding.subjectId = g.scope.subject) &&
  decide (p.binding.payloadDigest = g.scope.payloadDigest) &&
  !s.deployment.conversation.custody.durableRevoked

def beginSigning (g : Grant) (s : State) (p : Signing.Snapshot)
    (r : Signing.Role) (key : String) : Option Signing.State :=
  if signBinding g s p then Signing.beginClaim s.signing p r key else none

def signingAllowed (g : Grant) (s : State) (p : Signing.Snapshot) : Bool :=
  signBinding g s p && (Signing.finish s.signing p).1

inductive Event where
  | beginRead (o : Storage.Observation) (p : Conversation.Policy) (q : Conversation.ReadRequest)
  | finishRead (o : Storage.Observation) (p : Conversation.Policy) (q : Conversation.ReadRequest)
      (sink : Conversation.Sink) (xs : List Conversation.Projection)
  | beginSign (p : Signing.Snapshot) (r : Signing.Role) (key : String)
  | finishSign (p : Signing.Snapshot)
  | deploy (e : Cutover.DeploymentEvent)
  | revoke
  | restoreDatabase (registered databaseRevoked : Bool)

-- Every event is processed by the predecessor functions. Failed begin/commit
-- operations leave the state unchanged. Finish operations discard pending tickets.
-- Recovery, revocation and successful deployment invalidate both pending tickets.
def step (g : Grant) (s : State) : Event → State
  | .beginRead o p q =>
      match Cutover.beginRead s.deployment o g p q with
      | none => s
      | some t => { s with deployment := t }
  | .finishRead o p q sink xs =>
      { s with deployment := (Cutover.finishRead s.deployment o g p q sink xs).2 }
  | .beginSign p r key =>
      match beginSigning g s p r key with
      | none => s
      | some t => { s with signing := t }
  | .finishSign p => { s with signing := (Signing.finish s.signing p).2 }
  | .deploy e =>
      match Cutover.commitDeployment s.deployment e.next e.direction e.permit e.readiness e.now with
      | none => s
      | some t => { deployment := t, signing := { s.signing with pending := none } }
  | .revoke =>
      { deployment := { s.deployment with conversation :=
          ⟨advance g s.deployment.conversation.custody .revoke, none⟩ },
        signing := { s.signing with pending := none } }
  | .restoreDatabase registered databaseRevoked =>
      { deployment := { s.deployment with conversation :=
          ⟨advance g s.deployment.conversation.custody (.restoreDatabase registered databaseRevoked), none⟩ },
        signing := { s.signing with pending := none } }

-- Emissions are determined from the same pre-state as the corresponding step.
-- No deployment, signing or recovery event produces a protected read projection.
def readOutput (g : Grant) (s : State) : Event → Option (List Conversation.Projection)
  | .finishRead o p q sink xs => (Cutover.finishRead s.deployment o g p q sink xs).1
  | _ => none

def signOutput (g : Grant) (s : State) : Event → Bool
  | .finishSign p => signingAllowed g s p
  | _ => false

-- Obtain the exact post-state using the already checked R2/R4/R5 transitions.
theorem read_begin_state (g : Grant) (s t : Cutover.State) (o : Storage.Observation)
    (p : Conversation.Policy) (q : Conversation.ReadRequest)
    (h : Cutover.beginRead s o g p q = some t) :
    t = { s with conversation :=
      ⟨{ s.conversation.custody with consumed := true }, some (Conversation.ticketFor p q)⟩ } := by
  by_cases hg : Cutover.readBinding s q = true
  · cases hr : Storage.beginRead s.config.storage o g s.conversation p q with
    | none => simp [Cutover.beginRead, hg, hr] at h
    | some c =>
      have ht : { s with conversation := c } = t := by
        simpa [Cutover.beginRead, hg, hr] using h
      have hb := (Storage.begin_requires_both s.config.storage o g s.conversation c p q hr).2
      obtain ⟨_, k, hk, hc⟩ := Conversation.begin_result g s.conversation c p q hb
      rw [← ht, hc, (claim_result g q.request s.conversation.custody k hk).2]
  · simp [Cutover.beginRead, hg] at h

theorem read_finish_config (g : Grant) (s : Cutover.State) (o : Storage.Observation)
    (p : Conversation.Policy) (q : Conversation.ReadRequest) (sink : Conversation.Sink)
    (xs : List Conversation.Projection) :
    (Cutover.finishRead s o g p q sink xs).2.config = s.config := by
  by_cases h : Cutover.readBinding s q = true <;> simp [Cutover.finishRead, h]

theorem sign_begin_requires_claim (g : Grant) (s : State) (p : Signing.Snapshot)
    (r : Signing.Role) (key : String) (t : Signing.State)
    (h : beginSigning g s p r key = some t) :
    Signing.beginClaim s.signing p r key = some t := by
  by_cases hg : signBinding g s p = true
  · simpa [beginSigning, hg] using h
  · simp [beginSigning, hg] at h

def Preserves (s t : State) : Prop :=
  s.deployment.config.storage.epoch ≤ t.deployment.config.storage.epoch ∧
  (s.deployment.conversation.custody.consumed = true → t.deployment.conversation.custody.consumed = true) ∧
  (s.deployment.conversation.custody.durableRevoked = true → t.deployment.conversation.custody.durableRevoked = true) ∧
  (∀ r : Signing.Role, s.signing.used r = true → t.signing.used r = true)

theorem preserves_refl (s : State) : Preserves s s :=
  ⟨Nat.le_refl _, fun h => h, fun h => h, fun _ h => h⟩

theorem preserves_trans (s t u : State) (h : Preserves s t) (k : Preserves t u) : Preserves s u :=
  ⟨Nat.le_trans h.1 k.1, fun x => k.2.1 (h.2.1 x),
    fun x => k.2.2.1 (h.2.2.1 x), fun r x => k.2.2.2 r (h.2.2.2 r x)⟩

theorem step_preserves (g : Grant) (s : State) (e : Event) : Preserves s (step g s e) := by
  cases e with
  | beginRead o p q =>
    cases h : Cutover.beginRead s.deployment o g p q with
    | none => simpa only [step, h] using preserves_refl s
    | some t =>
      have ht := read_begin_state g s.deployment t o p q h
      simp [step, h, ht, Preserves]
  | finishRead o p q sink xs =>
    simp [step, Preserves, read_finish_config, Cutover.finish_preserves_custody]
  | beginSign p r key =>
    cases h : beginSigning g s p r key with
    | none => simpa only [step, h] using preserves_refl s
    | some t =>
      have hc := sign_begin_requires_claim g s p r key t h
      simp only [step, h, Preserves]
      exact ⟨Nat.le_refl _, fun x => x, fun x => x,
        fun k hk => Signing.claim_preserves_used s.signing t p r k key hc hk⟩
  | finishSign p => simp [step, Preserves, Signing.finish_preserves_used]
  | deploy e =>
    cases h : Cutover.commitDeployment s.deployment e.next e.direction e.permit e.readiness e.now with
    | none => simpa only [step, h] using preserves_refl s
    | some t =>
      have he := Cutover.commit_new_epoch s.deployment t e.next e.direction e.permit e.readiness e.now h
      have hc := Cutover.commit_preserves_custody s.deployment t e.next e.direction e.permit e.readiness e.now h
      simp only [step, h, Preserves, he, hc]
      exact ⟨Nat.le_succ _, fun x => x, fun x => x, fun _ x => x⟩
  | revoke => simp [step, Preserves, advance]
  | restoreDatabase registered databaseRevoked => simp [step, Preserves, advance]

def trace (g : Grant) (s : State) : List Event → State
  | [] => s
  | e :: es => trace g (step g s e) es

theorem trace_preserves (g : Grant) (s : State) (es : List Event) : Preserves s (trace g s es) := by
  induction es generalizing s with
  | nil => exact preserves_refl s
  | cons e es ih =>
    change Preserves s (trace g (step g s e) es)
    exact preserves_trans s (step g s e) (trace g (step g s e) es) (step_preserves g s e) (ih (step g s e))

theorem trace_no_second_claim (g : Grant) (s : State) (es : List Event) (q : Request)
    (h : s.deployment.conversation.custody.consumed = true) :
    claim g q (trace g s es).deployment.conversation.custody = none :=
  consumed_denied g q _ ((trace_preserves g s es).2.1 h)

theorem trace_revoked_claim_denied (g : Grant) (s : State) (es : List Event) (q : Request)
    (h : s.deployment.conversation.custody.durableRevoked = true) :
    claim g q (trace g s es).deployment.conversation.custody = none :=
  durable_revocation_denied g q _ ((trace_preserves g s es).2.2.1 h)

theorem trace_used_role_denied (g : Grant) (s : State) (es : List Event)
    (p : Signing.Snapshot) (r : Signing.Role) (key : String) (h : s.signing.used r = true) :
    beginSigning g (trace g s es) p r key = none := by
  have hu := (trace_preserves g s es).2.2.2 r h
  simp [beginSigning, Signing.used_role_denied _ p r key hu]

theorem trace_epoch_monotone (g : Grant) (s : State) (es : List Event) :
    s.deployment.config.storage.epoch ≤ (trace g s es).deployment.config.storage.epoch :=
  (trace_preserves g s es).1

theorem deployment_clears_both (g : Grant) (s : State) (e : Cutover.DeploymentEvent)
    (t : Cutover.State)
    (h : Cutover.commitDeployment s.deployment e.next e.direction e.permit e.readiness e.now = some t) :
    (step g s (.deploy e)).deployment.conversation.pending = none ∧
    (step g s (.deploy e)).signing.pending = none := by
  have hp := Cutover.commit_clears_pending s.deployment t e.next e.direction e.permit e.readiness e.now h
  simp [step, h, hp]

theorem revoke_clears_both (g : Grant) (s : State) :
    (step g s .revoke).deployment.conversation.pending = none ∧
    (step g s .revoke).signing.pending = none := by
  exact ⟨rfl, rfl⟩

theorem recovery_clears_both (g : Grant) (s : State) (a b : Bool) :
    (step g s (.restoreDatabase a b)).deployment.conversation.pending = none ∧
    (step g s (.restoreDatabase a b)).signing.pending = none := by
  exact ⟨rfl, rfl⟩

theorem output_requires_binding_storage (g : Grant) (s : State) (o : Storage.Observation)
    (p : Conversation.Policy) (q : Conversation.ReadRequest) (sink : Conversation.Sink)
    (xs ys : List Conversation.Projection)
    (h : readOutput g s (.finishRead o p q sink xs) = some ys) :
    Cutover.readBinding s.deployment q = true ∧ Storage.readGate s.deployment.config.storage o q = true ∧
    Conversation.release g s.deployment.conversation p q sink xs = some ys :=
  Cutover.finish_requires_binding_and_storage s.deployment o g p q sink xs ys h

theorem revoked_signing_denied (g : Grant) (s : State) (p : Signing.Snapshot)
    (h : s.deployment.conversation.custody.durableRevoked = true) :
    signOutput g s (.finishSign p) = false := by
  simp [signOutput, signingAllowed, signBinding, h]

theorem wrong_payload_signing_denied (g : Grant) (s : State) (p : Signing.Snapshot)
    (h : p.binding.payloadDigest ≠ g.scope.payloadDigest) :
    signOutput g s (.finishSign p) = false := by
  simp [signOutput, signingAllowed, signBinding, h]

theorem signing_does_not_disclose (g : Grant) (s : State) (p : Signing.Snapshot) :
    readOutput g s (.finishSign p) = none := rfl

theorem revoked_trace_signing_denied (g : Grant) (s : State) (es : List Event) (p : Signing.Snapshot)
    (h : s.deployment.conversation.custody.durableRevoked = true) :
    signOutput g (trace g s es) (.finishSign p) = false :=
  revoked_signing_denied g _ p ((trace_preserves g s es).2.2.1 h)

end ALLIS.ProductionClosure.System
