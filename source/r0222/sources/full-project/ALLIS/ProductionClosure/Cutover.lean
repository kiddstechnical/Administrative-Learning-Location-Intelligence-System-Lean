import ALLIS.ProductionClosure.Storage

/-! Candidate atomic deployment transition, not a live deployment procedure.
One fixed grant/custody identity, authentic permits and observations, trusted
clock, atomic commit, and durable state outside the replaced database are
assumptions. Both forward cutover and rollback require fresh exact authority;
rollback reuses an older release only under a new logical epoch. This does not
prove actual quiescence, crash recovery, filesystem atomicity or attachment. -/
namespace ALLIS.ProductionClosure.Cutover
open ALLIS.ProductionClosure

structure Configuration where
  releaseDigest : String
  runtimeDigest : String
  storage : Storage.StoragePlan
  deriving Repr

structure ConfigKey where
  releaseDigest : String
  runtimeDigest : String
  epoch : Nat
  parent : Storage.FileIdentity
  database : Storage.FileIdentity
  wal : Storage.FileIdentity
  shm : Storage.FileIdentity
  deriving DecidableEq, Repr

def key (c : Configuration) : ConfigKey :=
  ⟨c.releaseDigest, c.runtimeDigest, c.storage.epoch, c.storage.parent,
    c.storage.database, c.storage.wal, c.storage.shm⟩

inductive Direction where
  | forward | rollback
  deriving DecidableEq, Repr

structure Permit where
  source : ConfigKey
  target : ConfigKey
  direction : Direction
  issued : Nat
  expires : Nat
  administratorVerified : Bool
  guardianVerified : Bool
  notRevoked : Bool
  storageDesignationVerified : Bool
  readerScopeVerified : Bool
  writerScopeVerified : Bool
  sidecarScopeVerified : Bool
  deriving Repr

structure Readiness where
  technicalQualified : Bool
  leanSandboxApproved : Bool
  freshReconciled : Bool
  writersQuiescent : Bool
  readersDrained : Bool
  runtimeAttachmentVerified : Bool
  walAttachmentQualified : Bool
  aclScopeQualified : Bool
  executableProcedureQualified : Bool
  deriving Repr

structure State where
  config : Configuration
  conversation : Conversation.State
  deriving Repr

-- The authorization is for the entire source/target identity pair and direction.
def permitGate (s : State) (next : Configuration) (d : Direction) (a : Permit)
    (now : Nat) : Bool :=
  (decide (a.source = key s.config) && decide (a.target = key next) &&
    decide (a.direction = d)) &&
  (decide (a.issued ≤ now) && decide (now < a.expires) && a.notRevoked) &&
  (a.administratorVerified && a.guardianVerified && a.storageDesignationVerified &&
    a.readerScopeVerified && a.writerScopeVerified && a.sidecarScopeVerified)

def readinessGate (r : Readiness) : Bool :=
  r.technicalQualified && r.leanSandboxApproved && r.freshReconciled &&
  r.writersQuiescent && r.readersDrained && r.runtimeAttachmentVerified &&
  r.walAttachmentQualified && r.aclScopeQualified && r.executableProcedureQualified

def deploymentGate (s : State) (next : Configuration) (d : Direction) (a : Permit)
    (r : Readiness) (now : Nat) : Bool :=
  (permitGate s next d a now && readinessGate r) &&
  decide (next.storage.epoch = s.config.storage.epoch + 1)

-- Abstract commit only. A failed gate performs no transition. Partial effects
-- of a real failed deployment are explicitly outside this atomic abstraction.
def commitDeployment (s : State) (next : Configuration) (d : Direction) (a : Permit)
    (r : Readiness) (now : Nat) : Option State :=
  if deploymentGate s next d a r now then
    some ⟨next, { s.conversation with pending := none }⟩
  else none

theorem commit_result (s t : State) (next : Configuration) (d : Direction) (a : Permit)
    (r : Readiness) (now : Nat) (h : commitDeployment s next d a r now = some t) :
    deploymentGate s next d a r now = true ∧
    t = ⟨next, { s.conversation with pending := none }⟩ := by
  by_cases hg : deploymentGate s next d a r now = true
  · have ht : (⟨next, { s.conversation with pending := none }⟩ : State) = t := by
      simpa [commitDeployment, hg] using h
    exact ⟨hg, ht.symm⟩
  · simp [commitDeployment, hg] at h

theorem gate_exact_permit (s : State) (next : Configuration) (d : Direction) (a : Permit)
    (r : Readiness) (now : Nat) (h : deploymentGate s next d a r now = true) :
    a.source = key s.config ∧ a.target = key next ∧ a.direction = d := by
  simp only [deploymentGate, Bool.and_eq_true] at h
  have hp := h.1.1
  simp only [permitGate, Bool.and_eq_true] at hp
  exact ⟨of_decide_eq_true hp.1.1.1.1, of_decide_eq_true hp.1.1.1.2,
    of_decide_eq_true hp.1.1.2⟩

theorem wrong_source_denied (s : State) (next : Configuration) (d : Direction) (a : Permit)
    (r : Readiness) (now : Nat) (h : a.source ≠ key s.config) :
    commitDeployment s next d a r now = none := by
  simp [commitDeployment, deploymentGate, permitGate, h]

theorem wrong_target_denied (s : State) (next : Configuration) (d : Direction) (a : Permit)
    (r : Readiness) (now : Nat) (h : a.target ≠ key next) :
    commitDeployment s next d a r now = none := by
  simp [commitDeployment, deploymentGate, permitGate, h]

theorem wrong_direction_denied (s : State) (next : Configuration) (d : Direction) (a : Permit)
    (r : Readiness) (now : Nat) (h : a.direction ≠ d) :
    commitDeployment s next d a r now = none := by
  simp [commitDeployment, deploymentGate, permitGate, h]

theorem expired_permit_denied (s : State) (next : Configuration) (d : Direction) (a : Permit)
    (r : Readiness) (now : Nat) (h : a.expires ≤ now) :
    commitDeployment s next d a r now = none := by
  simp [commitDeployment, deploymentGate, permitGate, Nat.not_lt.mpr h]

theorem revoked_permit_denied (s : State) (next : Configuration) (d : Direction) (a : Permit)
    (r : Readiness) (now : Nat) (h : a.notRevoked = false) :
    commitDeployment s next d a r now = none := by
  simp [commitDeployment, deploymentGate, permitGate, h]

theorem missing_independent_authority_denied (s : State) (next : Configuration) (d : Direction)
    (a : Permit) (r : Readiness) (now : Nat)
    (h : a.administratorVerified = false ∨ a.guardianVerified = false) :
    commitDeployment s next d a r now = none := by
  rcases h with ha | hg
  · simp [commitDeployment, deploymentGate, permitGate, ha]
  · simp [commitDeployment, deploymentGate, permitGate, hg]

theorem missing_storage_designation_denied (s : State) (next : Configuration) (d : Direction)
    (a : Permit) (r : Readiness) (now : Nat) (h : a.storageDesignationVerified = false) :
    commitDeployment s next d a r now = none := by
  simp [commitDeployment, deploymentGate, permitGate, h]

theorem missing_lean_approval_denied (s : State) (next : Configuration) (d : Direction)
    (a : Permit) (r : Readiness) (now : Nat) (h : r.leanSandboxApproved = false) :
    commitDeployment s next d a r now = none := by
  simp [commitDeployment, deploymentGate, readinessGate, h]

theorem active_writers_denied (s : State) (next : Configuration) (d : Direction)
    (a : Permit) (r : Readiness) (now : Nat) (h : r.writersQuiescent = false) :
    commitDeployment s next d a r now = none := by
  simp [commitDeployment, deploymentGate, readinessGate, h]

theorem undrained_readers_denied (s : State) (next : Configuration) (d : Direction)
    (a : Permit) (r : Readiness) (now : Nat) (h : r.readersDrained = false) :
    commitDeployment s next d a r now = none := by
  simp [commitDeployment, deploymentGate, readinessGate, h]

theorem unbound_runtime_denied (s : State) (next : Configuration) (d : Direction)
    (a : Permit) (r : Readiness) (now : Nat) (h : r.runtimeAttachmentVerified = false) :
    commitDeployment s next d a r now = none := by
  simp [commitDeployment, deploymentGate, readinessGate, h]

theorem unqualified_procedure_denied (s : State) (next : Configuration) (d : Direction)
    (a : Permit) (r : Readiness) (now : Nat) (h : r.executableProcedureQualified = false) :
    commitDeployment s next d a r now = none := by
  simp [commitDeployment, deploymentGate, readinessGate, h]

theorem commit_new_epoch (s t : State) (next : Configuration) (d : Direction) (a : Permit)
    (r : Readiness) (now : Nat) (h : commitDeployment s next d a r now = some t) :
    t.config.storage.epoch = s.config.storage.epoch + 1 := by
  obtain ⟨hg, ht⟩ := commit_result s t next d a r now h
  simp only [deploymentGate, Bool.and_eq_true] at hg
  rw [ht]
  exact of_decide_eq_true hg.2

theorem commit_preserves_custody (s t : State) (next : Configuration) (d : Direction) (a : Permit)
    (r : Readiness) (now : Nat) (h : commitDeployment s next d a r now = some t) :
    t.conversation.custody = s.conversation.custody := by
  rw [(commit_result s t next d a r now h).2]

theorem commit_clears_pending (s t : State) (next : Configuration) (d : Direction) (a : Permit)
    (r : Readiness) (now : Nat) (h : commitDeployment s next d a r now = some t) :
    t.conversation.pending = none := by
  rw [(commit_result s t next d a r now h).2]

-- A rejected operation leaves the abstract committed state unchanged.
structure DeploymentEvent where
  next : Configuration
  direction : Direction
  permit : Permit
  readiness : Readiness
  now : Nat
  deriving Repr

def step (s : State) (e : DeploymentEvent) : State :=
  (commitDeployment s e.next e.direction e.permit e.readiness e.now).getD s

theorem denied_step_unchanged (s : State) (e : DeploymentEvent)
    (h : deploymentGate s e.next e.direction e.permit e.readiness e.now = false) :
    step s e = s := by
  simp [step, commitDeployment, h]

theorem step_preserves_custody (s : State) (e : DeploymentEvent) :
    (step s e).conversation.custody = s.conversation.custody := by
  cases h : commitDeployment s e.next e.direction e.permit e.readiness e.now with
  | none => simp [step, h]
  | some t => simpa [step, h] using
      commit_preserves_custody s t e.next e.direction e.permit e.readiness e.now h

theorem step_epoch_monotone (s : State) (e : DeploymentEvent) :
    s.config.storage.epoch ≤ (step s e).config.storage.epoch := by
  cases h : commitDeployment s e.next e.direction e.permit e.readiness e.now with
  | none => simp [step, h]
  | some t =>
      have he := commit_new_epoch s t e.next e.direction e.permit e.readiness e.now h
      simpa [step, h, he] using Nat.le_succ s.config.storage.epoch

def trace (s : State) : List DeploymentEvent → State
  | [] => s
  | e :: es => trace (step s e) es

theorem trace_preserves_custody (s : State) (es : List DeploymentEvent) :
    (trace s es).conversation.custody = s.conversation.custody := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
      exact (ih (step s e)).trans (step_preserves_custody s e)

theorem trace_epoch_monotone (s : State) (es : List DeploymentEvent) :
    s.config.storage.epoch ≤ (trace s es).config.storage.epoch := by
  induction es generalizing s with
  | nil => exact Nat.le_refl _
  | cons e es ih => exact Nat.le_trans (step_epoch_monotone s e) (ih (step s e))

theorem trace_consumed_denied (s : State) (es : List DeploymentEvent) (g : Grant) (q : Request)
    (h : s.conversation.custody.consumed = true) :
    claim g q (trace s es).conversation.custody = none := by
  rw [trace_preserves_custody]
  exact consumed_denied g q s.conversation.custody h

theorem trace_revoked_denied (s : State) (es : List DeploymentEvent) (g : Grant) (q : Request)
    (h : s.conversation.custody.durableRevoked = true) :
    claim g q (trace s es).conversation.custody = none := by
  rw [trace_preserves_custody]
  exact durable_revocation_denied g q s.conversation.custody h

-- Read entry points use the configuration held by the state, not an arbitrary
-- caller-selected plan. R5 checks current file observations at both boundaries.
def readBinding (s : State) (q : Conversation.ReadRequest) : Bool :=
  decide (q.request.scope.releaseDigest = s.config.releaseDigest) &&
  decide (q.request.scope.runtimeDigest = s.config.runtimeDigest) &&
  decide (q.request.scope.storageEpoch = s.config.storage.epoch)

def beginRead (s : State) (o : Storage.Observation) (g : Grant)
    (p : Conversation.Policy) (q : Conversation.ReadRequest) : Option State :=
  if readBinding s q then
    (Storage.beginRead s.config.storage o g s.conversation p q).map
      (fun c => { s with conversation := c })
  else none

def finishRead (s : State) (o : Storage.Observation) (g : Grant)
    (p : Conversation.Policy) (q : Conversation.ReadRequest) (sink : Conversation.Sink)
    (xs : List Conversation.Projection) : Option (List Conversation.Projection) × State :=
  if readBinding s q then
    let f := Storage.finishRead s.config.storage o g s.conversation p q sink xs
    (f.1, { s with conversation := f.2 })
  else (none, { s with conversation := { s.conversation with pending := none } })

theorem stale_read_denied (s : State) (o : Storage.Observation) (g : Grant)
    (p : Conversation.Policy) (q : Conversation.ReadRequest)
    (h : q.request.scope.storageEpoch ≠ s.config.storage.epoch) :
    beginRead s o g p q = none := by
  simp [beginRead, readBinding, h]

theorem stale_disclosure_denied (s : State) (o : Storage.Observation) (g : Grant)
    (p : Conversation.Policy) (q : Conversation.ReadRequest) (sink : Conversation.Sink)
    (xs : List Conversation.Projection)
    (h : q.request.scope.storageEpoch ≠ s.config.storage.epoch) :
    (finishRead s o g p q sink xs).1 = none := by
  simp [finishRead, readBinding, h]

theorem finish_preserves_custody (s : State) (o : Storage.Observation) (g : Grant)
    (p : Conversation.Policy) (q : Conversation.ReadRequest) (sink : Conversation.Sink)
    (xs : List Conversation.Projection) :
    (finishRead s o g p q sink xs).2.conversation.custody = s.conversation.custody := by
  by_cases h : readBinding s q = true
  · simp [finishRead, h, Storage.finish_preserves_custody]
  · simp [finishRead, h]

theorem finish_requires_binding_and_storage (s : State) (o : Storage.Observation) (g : Grant)
    (p : Conversation.Policy) (q : Conversation.ReadRequest) (sink : Conversation.Sink)
    (xs ys : List Conversation.Projection)
    (h : (finishRead s o g p q sink xs).1 = some ys) :
    readBinding s q = true ∧ Storage.readGate s.config.storage o q = true ∧
    Conversation.release g s.conversation p q sink xs = some ys := by
  by_cases hg : readBinding s q = true
  · have hf : (Storage.finishRead s.config.storage o g s.conversation p q sink xs).1 = some ys := by
      simpa [finishRead, hg] using h
    exact ⟨hg, Storage.finish_requires_both s.config.storage o g s.conversation p q sink xs ys hf⟩
  · simp [finishRead, hg] at h

end ALLIS.ProductionClosure.Cutover
