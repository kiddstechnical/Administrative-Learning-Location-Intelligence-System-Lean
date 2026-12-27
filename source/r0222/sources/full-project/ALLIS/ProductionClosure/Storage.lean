import ALLIS.ProductionClosure.Conversation

/-! Candidate abstraction of the R0132 storage guard and Stage09 read-only
WAL anchor. The logical epoch is a model label, not a replacement for the
source's exact file-identity checks. No OS, SQLite, ACL or concurrent root
mutation safety is inferred. Authorization and observations are trusted inputs.
This module adds a gate to the R4R1 abstract protected read, not a claim that
Stage09 currently executes that read in production. -/
namespace ALLIS.ProductionClosure.Storage
open ALLIS.ProductionClosure

structure FileIdentity where
  device : Nat
  inode : Nat
  uid : Nat
  gid : Nat
  mode : Nat
  deriving DecidableEq, Repr

structure StoragePlan where
  epoch : Nat
  parent : FileIdentity
  database : FileIdentity
  wal : FileIdentity
  shm : FileIdentity
  deriving Repr

structure Observation where
  parent : FileIdentity
  database : FileIdentity
  wal : FileIdentity
  shm : FileIdentity
  canonicalTypes : Bool
  exactTripletNames : Bool
  exactSiblings : Bool
  maskCustody : Bool
  sidecarPolicyMatches : Bool
  containerMatches : Bool
  noStorageAliases : Bool
  stage09ReadOnly : Bool
  noStaleRestart : Bool
  walMode : Bool
  readerAnchorStable : Bool
  writerAnchorHeld : Bool
  readerAuthorized : Bool
  writerAuthorized : Bool
  ledgerSnapshotExact : Bool
  deriving Repr

-- Deployment-specific review bounds, not a universal Linux policy.
-- 432 decimal = 0660 octal. Exact proposed metadata is a separate check.
def sidecarBounds (f : FileIdentity) : Bool :=
  decide (f.device = 66306) && (decide (f.uid = 0) || decide (f.uid = 994)) &&
  decide (f.gid = 981) && decide (f.mode = 432)

def identityGate (p : StoragePlan) (o : Observation) : Bool :=
  (decide (o.parent = p.parent) && decide (o.database = p.database)) &&
  (decide (o.wal = p.wal) && decide (o.shm = p.shm))

def lifecycleGate (o : Observation) : Bool :=
  o.canonicalTypes && o.exactTripletNames && o.exactSiblings && o.maskCustody &&
  o.sidecarPolicyMatches && sidecarBounds o.wal && sidecarBounds o.shm &&
  o.containerMatches && o.noStorageAliases && o.stage09ReadOnly &&
  o.noStaleRestart && o.walMode && o.readerAnchorStable && o.writerAnchorHeld &&
  o.readerAuthorized && o.writerAuthorized

def readGate (p : StoragePlan) (o : Observation) (q : Conversation.ReadRequest) : Bool :=
  (identityGate p o && lifecycleGate o) &&
  (decide (q.request.scope.storageEpoch = p.epoch) && o.ledgerSnapshotExact)

theorem gate_exact_identities (p : StoragePlan) (o : Observation) (q : Conversation.ReadRequest)
    (h : readGate p o q = true) :
    o.parent = p.parent ∧ o.database = p.database ∧ o.wal = p.wal ∧ o.shm = p.shm := by
  simp only [readGate, Bool.and_eq_true] at h
  have hi := h.1.1
  simp only [identityGate, Bool.and_eq_true] at hi
  exact ⟨of_decide_eq_true hi.1.1, of_decide_eq_true hi.1.2,
    of_decide_eq_true hi.2.1, of_decide_eq_true hi.2.2⟩

theorem gate_exact_epoch (p : StoragePlan) (o : Observation) (q : Conversation.ReadRequest)
    (h : readGate p o q = true) : q.request.scope.storageEpoch = p.epoch := by
  simp only [readGate, Bool.and_eq_true] at h
  exact of_decide_eq_true h.2.1

theorem parent_drift_denied (p : StoragePlan) (o : Observation) (q : Conversation.ReadRequest)
    (h : o.parent ≠ p.parent) : readGate p o q = false := by
  simp [readGate, identityGate, h]

theorem database_drift_denied (p : StoragePlan) (o : Observation) (q : Conversation.ReadRequest)
    (h : o.database ≠ p.database) : readGate p o q = false := by
  simp [readGate, identityGate, h]

theorem wal_drift_denied (p : StoragePlan) (o : Observation) (q : Conversation.ReadRequest)
    (h : o.wal ≠ p.wal) : readGate p o q = false := by
  simp [readGate, identityGate, h]

theorem shm_drift_denied (p : StoragePlan) (o : Observation) (q : Conversation.ReadRequest)
    (h : o.shm ≠ p.shm) : readGate p o q = false := by
  simp [readGate, identityGate, h]

theorem stale_epoch_denied (p : StoragePlan) (o : Observation) (q : Conversation.ReadRequest)
    (h : q.request.scope.storageEpoch ≠ p.epoch) : readGate p o q = false := by
  simp [readGate, h]

theorem sibling_drift_denied (p : StoragePlan) (o : Observation) (q : Conversation.ReadRequest)
    (h : o.exactSiblings = false) : readGate p o q = false := by
  simp [readGate, lifecycleGate, h]

theorem sidecar_policy_denied (p : StoragePlan) (o : Observation) (q : Conversation.ReadRequest)
    (h : o.sidecarPolicyMatches = false) : readGate p o q = false := by
  simp [readGate, lifecycleGate, h]

theorem alias_denied (p : StoragePlan) (o : Observation) (q : Conversation.ReadRequest)
    (h : o.noStorageAliases = false) : readGate p o q = false := by
  simp [readGate, lifecycleGate, h]

theorem writable_reader_denied (p : StoragePlan) (o : Observation) (q : Conversation.ReadRequest)
    (h : o.stage09ReadOnly = false) : readGate p o q = false := by
  simp [readGate, lifecycleGate, h]

theorem missing_reader_authority_denied (p : StoragePlan) (o : Observation) (q : Conversation.ReadRequest)
    (h : o.readerAuthorized = false) : readGate p o q = false := by
  simp [readGate, lifecycleGate, h]

theorem missing_writer_authority_denied (p : StoragePlan) (o : Observation) (q : Conversation.ReadRequest)
    (h : o.writerAuthorized = false) : readGate p o q = false := by
  simp [readGate, lifecycleGate, h]

theorem lost_writer_anchor_denied (p : StoragePlan) (o : Observation) (q : Conversation.ReadRequest)
    (h : o.writerAnchorHeld = false) : readGate p o q = false := by
  simp [readGate, lifecycleGate, h]

theorem unstable_reader_anchor_denied (p : StoragePlan) (o : Observation) (q : Conversation.ReadRequest)
    (h : o.readerAnchorStable = false) : readGate p o q = false := by
  simp [readGate, lifecycleGate, h]

theorem stale_restart_denied (p : StoragePlan) (o : Observation) (q : Conversation.ReadRequest)
    (h : o.noStaleRestart = false) : readGate p o q = false := by
  simp [readGate, lifecycleGate, h]

theorem ledger_snapshot_denied (p : StoragePlan) (o : Observation) (q : Conversation.ReadRequest)
    (h : o.ledgerSnapshotExact = false) : readGate p o q = false := by
  simp [readGate, h]

-- Admission delegates to the existing R4R1 transition, including R2 claim.
def beginRead (p : StoragePlan) (o : Observation) (g : Grant) (s : Conversation.State)
    (policy : Conversation.Policy) (q : Conversation.ReadRequest) : Option Conversation.State :=
  if readGate p o q then Conversation.beginRead g s policy q else none

theorem begin_requires_both (p : StoragePlan) (o : Observation) (g : Grant)
    (s t : Conversation.State) (policy : Conversation.Policy) (q : Conversation.ReadRequest)
    (h : beginRead p o g s policy q = some t) :
    readGate p o q = true ∧ Conversation.beginRead g s policy q = some t := by
  by_cases hg : readGate p o q = true
  · exact ⟨hg, by simpa [beginRead, hg] using h⟩
  · simp [beginRead, hg] at h

theorem begin_consumes (p : StoragePlan) (o : Observation) (g : Grant)
    (s t : Conversation.State) (policy : Conversation.Policy) (q : Conversation.ReadRequest)
    (h : beginRead p o g s policy q = some t) : t.custody.consumed = true := by
  exact Conversation.begin_consumes g s t policy q (begin_requires_both p o g s t policy q h).2

-- The caller must supply a fresh observation of the same authorized plan.
-- On denial or success the pending ticket is removed, not the spent bit.
def finishRead (p : StoragePlan) (o : Observation) (g : Grant) (s : Conversation.State)
    (policy : Conversation.Policy) (q : Conversation.ReadRequest) (sink : Conversation.Sink)
    (xs : List Conversation.Projection) : Option (List Conversation.Projection) × Conversation.State :=
  ((if readGate p o q then Conversation.release g s policy q sink xs else none),
    { s with pending := none })

theorem finish_requires_both (p : StoragePlan) (o : Observation) (g : Grant)
    (s : Conversation.State) (policy : Conversation.Policy) (q : Conversation.ReadRequest)
    (sink : Conversation.Sink) (xs ys : List Conversation.Projection)
    (h : (finishRead p o g s policy q sink xs).1 = some ys) :
    readGate p o q = true ∧ Conversation.release g s policy q sink xs = some ys := by
  by_cases hg : readGate p o q = true
  · exact ⟨hg, by simpa [finishRead, hg] using h⟩
  · simp [finishRead, hg] at h

theorem finish_drift_denied (p : StoragePlan) (o : Observation) (g : Grant)
    (s : Conversation.State) (policy : Conversation.Policy) (q : Conversation.ReadRequest)
    (sink : Conversation.Sink) (xs : List Conversation.Projection) (h : readGate p o q = false) :
    (finishRead p o g s policy q sink xs).1 = none := by
  simp [finishRead, h]

theorem finish_preserves_custody (p : StoragePlan) (o : Observation) (g : Grant)
    (s : Conversation.State) (policy : Conversation.Policy) (q : Conversation.ReadRequest)
    (sink : Conversation.Sink) (xs : List Conversation.Projection) :
    (finishRead p o g s policy q sink xs).2.custody = s.custody := by
  rfl

theorem finish_clears_pending (p : StoragePlan) (o : Observation) (g : Grant)
    (s : Conversation.State) (policy : Conversation.Policy) (q : Conversation.ReadRequest)
    (sink : Conversation.Sink) (xs : List Conversation.Projection) :
    (finishRead p o g s policy q sink xs).2.pending = none := by
  rfl

-- A database-only recovery after a guarded admission cannot restore its spent
-- bit, within the existing R2 durable-custody trace model. This is not a SQL
-- transaction/atomicity proof or a proof about loss of the durable witness.
theorem admitted_trace_cannot_reclaim (p : StoragePlan) (o : Observation) (g : Grant)
    (s t : Conversation.State) (policy : Conversation.Policy) (q : Conversation.ReadRequest)
    (next : Request) (es : List Event) (h : beginRead p o g s policy q = some t) :
    claim g next (run g t.custody es) = none := by
  apply consumed_denied
  exact trace_preserves_consumption g t.custody es (begin_consumes p o g s t policy q h)

end ALLIS.ProductionClosure.Storage
