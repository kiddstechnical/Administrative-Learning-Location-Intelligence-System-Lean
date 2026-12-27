import Std

/-!
Candidate abstraction of R0133 exact-payload custody and revocation contracts.
One fixed, authenticated grant identity per state machine. Digest values are opaque
strings; signature verification, clock, durable storage and atomic claim are trusted
inputs/transition assumptions, not implementations proved by this module.
-/
namespace ALLIS.ProductionClosure

structure Scope where
  releaseDigest : String
  requestId : String
  payloadDigest : String
  subject : String
  recipient : String
  purpose : String
  runtimeDigest : String
  storageEpoch : Nat
  operation : String
  projection : String
  deriving DecidableEq, Repr

structure Grant where
  scope : Scope
  issued : Nat
  expires : Nat
  subjectVerified : Bool
  guardianVerified : Bool
  independentPolicyVerified : Bool
  deriving Repr

structure Request where
  scope : Scope
  now : Nat
  deriving Repr

structure Custody where
  registered : Bool
  witnessRegistered : Bool
  databaseRevoked : Bool
  durableRevoked : Bool
  consumed : Bool
  deriving DecidableEq, Repr

def eligible (g : Grant) (q : Request) (s : Custody) : Bool :=
  decide (g.scope = q.scope) &&
  decide (g.issued ≤ q.now) && decide (q.now < g.expires) &&
  decide (q.scope.operation = "memory.read") &&
  decide (q.scope.projection = "summary") &&
  g.subjectVerified && g.guardianVerified && g.independentPolicyVerified &&
  s.registered && s.witnessRegistered && !s.databaseRevoked &&
  !s.durableRevoked && !s.consumed

def claim (g : Grant) (q : Request) (s : Custody) : Option Custody :=
  if eligible g q s then some { s with consumed := true } else none

theorem claim_result (g : Grant) (q : Request) (s t : Custody)
    (h : claim g q s = some t) :
    eligible g q s = true ∧ t = { s with consumed := true } := by
  by_cases ok : eligible g q s = true
  · have hs : { s with consumed := true } = t := by
      simpa [claim, ok] using h
    exact ⟨ok, hs.symm⟩
  · simp [claim, ok] at h

theorem scope_mismatch_denied (g : Grant) (q : Request) (s : Custody)
    (h : g.scope ≠ q.scope) : claim g q s = none := by
  simp [claim, eligible, h]

theorem expired_denied (g : Grant) (q : Request) (s : Custody)
    (h : g.expires ≤ q.now) : claim g q s = none := by
  simp [claim, eligible, Nat.not_lt.mpr h]

theorem premature_denied (g : Grant) (q : Request) (s : Custody)
    (h : q.now < g.issued) : claim g q s = none := by
  simp [claim, eligible, Nat.not_le.mpr h]

theorem missing_witness_denied (g : Grant) (q : Request) (s : Custody)
    (h : s.witnessRegistered = false) : claim g q s = none := by
  simp [claim, eligible, h]

theorem missing_guardian_denied (g : Grant) (q : Request) (s : Custody)
    (h : g.guardianVerified = false) : claim g q s = none := by
  simp [claim, eligible, h]

theorem missing_subject_denied (g : Grant) (q : Request) (s : Custody)
    (h : g.subjectVerified = false) : claim g q s = none := by
  simp [claim, eligible, h]

theorem missing_policy_denied (g : Grant) (q : Request) (s : Custody)
    (h : g.independentPolicyVerified = false) : claim g q s = none := by
  simp [claim, eligible, h]

theorem consumed_denied (g : Grant) (q : Request) (s : Custody)
    (h : s.consumed = true) : claim g q s = none := by
  simp [claim, eligible, h]

theorem durable_revocation_denied (g : Grant) (q : Request) (s : Custody)
    (h : s.durableRevoked = true) : claim g q s = none := by
  simp [claim, eligible, h]

theorem claim_consumes (g : Grant) (q : Request) (s t : Custody)
    (h : claim g q s = some t) : t.consumed = true := by
  simp [(claim_result g q s t h).2]

inductive Event where
  | attempt (q : Request)
  | revoke
  | restoreDatabase (registered databaseRevoked : Bool)
  | backendFinished (success : Bool)
  deriving Repr

-- Rollback affects the database fields only; the durable witness and spent bit
-- are outside this rollback domain. Destruction of that custody is out of model.
def advance (g : Grant) (s : Custody) : Event → Custody
  | .attempt q => (claim g q s).getD s
  | .revoke => { s with durableRevoked := true, databaseRevoked := true }
  | .restoreDatabase registered databaseRevoked =>
      { s with registered := registered, databaseRevoked := databaseRevoked }
  | .backendFinished _ => s

theorem step_preserves_consumption (g : Grant) (s : Custody) (e : Event)
    (h : s.consumed = true) : (advance g s e).consumed = true := by
  cases e <;> simp [advance, claim, eligible, h]

theorem step_preserves_revocation (g : Grant) (s : Custody) (e : Event)
    (h : s.durableRevoked = true) : (advance g s e).durableRevoked = true := by
  cases e <;> simp [advance, claim, eligible, h]

def run (g : Grant) (s : Custody) : List Event → Custody
  | [] => s
  | e :: es => run g (advance g s e) es

theorem trace_preserves_consumption (g : Grant) (s : Custody) (es : List Event)
    (h : s.consumed = true) : (run g s es).consumed = true := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih =>
      apply ih
      exact step_preserves_consumption g s e h

theorem trace_preserves_revocation (g : Grant) (s : Custody) (es : List Event)
    (h : s.durableRevoked = true) : (run g s es).durableRevoked = true := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih =>
      apply ih
      exact step_preserves_revocation g s e h

theorem no_second_claim (g : Grant) (q next : Request) (s t : Custody)
    (h : claim g q s = some t) (es : List Event) :
    claim g next (run g t es) = none := by
  apply consumed_denied
  exact trace_preserves_consumption g t es (claim_consumes g q s t h)

theorem revoked_trace_denied (g : Grant) (s : Custody) (q : Request) (es : List Event) :
    claim g q (run g (advance g s .revoke) es) = none := by
  apply durable_revocation_denied
  apply trace_preserves_revocation
  rfl

end ALLIS.ProductionClosure
