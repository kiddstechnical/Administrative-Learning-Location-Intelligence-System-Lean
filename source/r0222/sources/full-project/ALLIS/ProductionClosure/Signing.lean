import Std

/-! Abstract per-request signing custody, not a protected-execution authorization.
Each instance is for one request ID. Claims are atomic and serialized; committed
rows survive failure. Verification booleans and grant digests are trusted inputs.
The actual SQL, crypto, callback ownership and runtime attachment are not proved.
-/
namespace ALLIS.ProductionClosure.Signing

inductive Role where
  | subject
  | guardian
  deriving DecidableEq, Repr

-- The durable store compares this tuple for every row of the same request.
structure Binding where
  requestId : String
  subjectId : String
  policyDigest : String
  adoptionDigest : String
  payloadDigest : String
  deriving DecidableEq, Repr

structure Snapshot where
  binding : Binding
  grantDigest : String
  subjectKey : String
  guardianKey : String
  exactScope : Bool
  currentInterval : Bool
  independentGrant : Bool
  ledgerBefore : Bool
  ledgerAfter : Bool
  revocationBefore : Bool
  revocationAfter : Bool
  subjectKeyOwnership : Bool
  deriving Repr

def keyFor (p : Snapshot) : Role → String
  | .subject => p.subjectKey
  | .guardian => p.guardianKey

def verified (p : Snapshot) : Bool :=
  p.exactScope && p.currentInterval && p.independentGrant &&
  p.ledgerBefore && p.ledgerAfter && p.revocationBefore &&
  p.revocationAfter && p.subjectKeyOwnership &&
  decide (p.subjectKey ≠ p.guardianKey)

structure Ticket where
  role : Role
  binding : Binding
  grantDigest : String
  keyId : String
  deriving DecidableEq, Repr

structure State where
  requestId : String
  bound : Option Binding
  used : Role → Bool
  pending : Option Ticket

def empty (requestId : String) : State := ⟨requestId, none, fun _ => false, none⟩

def canClaim (s : State) (p : Snapshot) (r : Role) (key : String) : Bool :=
  verified p && decide (s.requestId = p.binding.requestId) &&
  decide (key = keyFor p r) && !s.used r &&
  decide (s.pending = none) &&
  decide (s.bound = none ∨ s.bound = some p.binding)

def recordClaim (s : State) (p : Snapshot) (r : Role) (key : String) : State :=
  { s with bound := some p.binding,
           used := fun k => s.used k || decide (k = r),
           pending := some ⟨r, p.binding, p.grantDigest, key⟩ }

def beginClaim (s : State) (p : Snapshot) (r : Role) (key : String) : Option State :=
  if canClaim s p r key then some (recordClaim s p r key) else none

theorem begin_result (s t : State) (p : Snapshot) (r : Role) (key : String)
    (h : beginClaim s p r key = some t) :
    canClaim s p r key = true ∧ t = recordClaim s p r key := by
  by_cases ok : canClaim s p r key = true
  · have ht : recordClaim s p r key = t := by
      simpa [beginClaim, ok] using h
    exact ⟨ok, ht.symm⟩
  · simp [beginClaim, ok] at h

theorem used_role_denied (s : State) (p : Snapshot) (r : Role) (key : String)
    (h : s.used r = true) : beginClaim s p r key = none := by
  simp [beginClaim, canClaim, h]

theorem wrong_request_denied (s : State) (p : Snapshot) (r : Role) (key : String)
    (h : s.requestId ≠ p.binding.requestId) : beginClaim s p r key = none := by
  simp [beginClaim, canClaim, h]

theorem wrong_key_denied (s : State) (p : Snapshot) (r : Role) (key : String)
    (h : key ≠ keyFor p r) : beginClaim s p r key = none := by
  simp [beginClaim, canClaim, h]

theorem changed_binding_denied (s : State) (p : Snapshot) (r : Role) (key : String)
    (b : Binding) (hb : s.bound = some b) (hne : b ≠ p.binding) :
    beginClaim s p r key = none := by
  simp [beginClaim, canClaim, hb, hne]

theorem claim_marks_role (s t : State) (p : Snapshot) (r : Role) (key : String)
    (h : beginClaim s p r key = some t) : t.used r = true := by
  rw [(begin_result s t p r key h).2]
  simp [recordClaim]

theorem claim_preserves_other_role (s t : State) (p : Snapshot) (r k : Role) (key : String)
    (h : beginClaim s p r key = some t) (hne : k ≠ r) : t.used k = s.used k := by
  rw [(begin_result s t p r key h).2]
  simp [recordClaim, hne]

theorem claim_preserves_used (s t : State) (p : Snapshot) (r k : Role) (key : String)
    (h : beginClaim s p r key = some t) (hu : s.used k = true) : t.used k = true := by
  rw [(begin_result s t p r key h).2]
  simp [recordClaim, hu]

-- This is permission to invoke the signing backend, not a signature or MAR.
-- The pending ticket is removed even when revalidation denies invocation.
def invokeAllowed (s : State) (p : Snapshot) : Bool :=
  match s.pending with
  | none => false
  | some t => verified p && s.used t.role &&
      decide (s.requestId = p.binding.requestId) &&
      decide (s.bound = some t.binding) &&
      decide (t.binding = p.binding) &&
      decide (t.grantDigest = p.grantDigest) &&
      decide (t.keyId = keyFor p t.role)

def finish (s : State) (p : Snapshot) : Bool × State :=
  (invokeAllowed s p, { s with pending := none })

theorem changed_grant_denies_invocation (s : State) (p : Snapshot) (t : Ticket)
    (hp : s.pending = some t) (h : t.grantDigest ≠ p.grantDigest) :
    (finish s p).1 = false := by
  simp [finish, invokeAllowed, hp, h]

theorem final_ledger_denies_invocation (s : State) (p : Snapshot)
    (h : p.ledgerAfter = false) : (finish s p).1 = false := by
  cases hp : s.pending <;> simp [finish, invokeAllowed, hp, verified, h]

theorem final_revocation_denies_invocation (s : State) (p : Snapshot)
    (h : p.revocationAfter = false) : (finish s p).1 = false := by
  cases hp : s.pending <;> simp [finish, invokeAllowed, hp, verified, h]

theorem signer_collision_denies_invocation (s : State) (p : Snapshot)
    (h : p.subjectKey = p.guardianKey) : (finish s p).1 = false := by
  cases hp : s.pending <;> simp [finish, invokeAllowed, hp, verified, h]

theorem finish_preserves_used (s : State) (p : Snapshot) (r : Role) :
    (finish s p).2.used r = s.used r := by rfl

theorem no_repeat_invocation (s : State) (p next : Snapshot) :
    (finish (finish s p).2 next).1 = false := by rfl

theorem denied_or_successful_finish_cannot_restore_claim
    (s t : State) (p after next : Snapshot) (r : Role) (key nextKey : String)
    (h : beginClaim s p r key = some t) :
    beginClaim (finish t after).2 next r nextKey = none := by
  apply used_role_denied
  rw [finish_preserves_used]
  exact claim_marks_role s t p r key h

-- No mutation or role escalation follows from technical eligibility alone.
structure ReleaseDecision where
  technicalEligible : Bool
  independentExecution : Bool
  independentActivation : Bool

def mayExecute (d : ReleaseDecision) : Bool := d.independentExecution
def mayActivate (d : ReleaseDecision) : Bool := d.technicalEligible && d.independentActivation

theorem technical_eligibility_not_execution (d : ReleaseDecision)
    (h : d.independentExecution = false) : mayExecute d = false := h

theorem technical_eligibility_not_activation (d : ReleaseDecision)
    (h : d.independentActivation = false) : mayActivate d = false := by
  simp [mayActivate, h]

-- Synthetic fixture, not a real identity, grant, or signature.
private def fixtureBinding : Binding := ⟨"request", "subject", "policy", "adoption", "payload"⟩
private def fixture : Snapshot :=
  ⟨fixtureBinding, "grant", "subject-key", "guardian-key", true, true,
   true, true, true, true, true, true⟩
private def firstClaim : State :=
  (beginClaim (empty "request") fixture .subject "subject-key").getD (empty "request")
private def afterSubject : State := (finish firstClaim fixture).2
private def secondClaim : State :=
  (beginClaim afterSubject fixture .guardian "guardian-key").getD afterSubject

theorem fixture_two_distinct_roles_can_invoke :
    (finish firstClaim fixture).1 = true ∧
    (finish secondClaim fixture).1 = true ∧
    secondClaim.used .subject = true ∧ secondClaim.used .guardian = true := by
  decide

theorem fixture_failed_revalidation_burns_claim :
    (finish firstClaim { fixture with ledgerAfter := false }).1 = false ∧
    ((finish firstClaim { fixture with ledgerAfter := false }).2.used .subject) = true := by
  decide

end ALLIS.ProductionClosure.Signing
