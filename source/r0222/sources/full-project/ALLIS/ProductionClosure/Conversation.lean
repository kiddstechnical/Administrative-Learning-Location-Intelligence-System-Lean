import ALLIS.ProductionClosure.Authority

/-! Bounded protected read/projection model. One fixed authenticated grant per
machine, atomic serialized transitions, authentic policy-to-payload binding,
trusted identity, clock, provenance, minimization and disclosure checks.
No inference about actual callback values, LLM behavior, side channels, SQL,
cryptography, cross-role receipt issuance or runtime attachment is proved. -/
namespace ALLIS.ProductionClosure.Conversation
open ALLIS.ProductionClosure

inductive Lane where
  | publicCivic | privatePerson
  deriving DecidableEq, Repr

inductive Sink where
  | privateRecipient | publicEvidence | commonPacket | durableMemory
  deriving DecidableEq, Repr

structure Policy where
  scope : Scope
  refs : List String
  fields : List String
  bindingVerified : Bool
  useVerified : Bool
  disclosureVerified : Bool
  retentionValid : Bool
  deriving Repr

structure ReadRequest where
  request : Request
  lane : Lane
  authenticatedSubject : Option String
  refs : List String
  deriving Repr

-- An explicit bounded list check; the result applies to every requested ref.
def allOK {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allOK p xs

theorem allOK_member {α : Type} (p : α → Bool) (xs : List α) (x : α)
    (h : allOK p xs = true) (hx : x ∈ xs) : p x = true := by
  induction xs with
  | nil => simp at hx
  | cons a rest ih =>
      have hboth : p a = true ∧ allOK p rest = true := by
        simpa only [allOK, Bool.and_eq_true] using h
      rcases List.mem_cons.mp hx with heq | hmem
      · rw [heq] <;> exact hboth.1
      · exact ih hboth.2 hmem

def validRefs (refs : List String) : Bool :=
  !refs.isEmpty && decide refs.Nodup && allOK (fun r => decide (r ≠ "")) refs

def preflight (p : Policy) (q : ReadRequest) : Bool :=
  (decide (q.lane = .privatePerson) &&
  decide (q.authenticatedSubject = some q.request.scope.subject) &&
  decide (p.scope = q.request.scope) && p.bindingVerified && p.useVerified &&
  p.retentionValid && validRefs p.refs && validRefs q.refs &&
  !p.fields.isEmpty && allOK (fun f => decide (f ≠ "")) p.fields) &&
  allOK (fun r => decide (r ∈ p.refs)) q.refs

structure Ticket where
  scope : Scope
  refs : List String
  fields : List String
  startedAt : Nat
  deriving DecidableEq, Repr

structure State where
  custody : Custody
  pending : Option Ticket
  deriving Repr

def ticketFor (p : Policy) (q : ReadRequest) : Ticket :=
  ⟨q.request.scope, q.refs, p.fields, q.request.now⟩

def startGate (s : State) (p : Policy) (q : ReadRequest) : Bool :=
  preflight p q && decide (s.pending = none)

def beginRead (g : Grant) (s : State) (p : Policy) (q : ReadRequest) : Option State :=
  if startGate s p q then
    (claim g q.request s.custody).map (fun c => ⟨c, some (ticketFor p q)⟩)
  else none

theorem begin_result (g : Grant) (s t : State) (p : Policy) (q : ReadRequest)
    (h : beginRead g s p q = some t) :
    startGate s p q = true ∧ ∃ c : Custody,
      claim g q.request s.custody = some c ∧ t = ⟨c, some (ticketFor p q)⟩ := by
  by_cases hg : startGate s p q = true
  · cases hc : claim g q.request s.custody with
    | none => simp [beginRead, hg, hc] at h
    | some c =>
        have ht : (⟨c, some (ticketFor p q)⟩ : State) = t := by
          simpa [beginRead, hg, hc] using h
        exact ⟨hg, c, rfl, ht.symm⟩
  · simp [beginRead, hg] at h

theorem public_civic_denied (g : Grant) (s : State) (p : Policy) (q : ReadRequest)
    (h : q.lane = .publicCivic) : beginRead g s p q = none := by
  simp [beginRead, startGate, preflight, h]

theorem wrong_subject_denied (g : Grant) (s : State) (p : Policy) (q : ReadRequest)
    (h : q.authenticatedSubject ≠ some q.request.scope.subject) : beginRead g s p q = none := by
  simp [beginRead, startGate, preflight, h]

theorem absent_use_authority_denied (g : Grant) (s : State) (p : Policy) (q : ReadRequest)
    (h : p.useVerified = false) : beginRead g s p q = none := by
  simp [beginRead, startGate, preflight, h]

theorem unverified_policy_binding_denied (g : Grant) (s : State) (p : Policy) (q : ReadRequest)
    (h : p.bindingVerified = false) : beginRead g s p q = none := by
  simp [beginRead, startGate, preflight, h]

theorem admitted_refs_in_scope (g : Grant) (s t : State) (p : Policy) (q : ReadRequest)
    (h : beginRead g s p q = some t) (r : String) (hr : r ∈ q.refs) : r ∈ p.refs := by
  have hg := (begin_result g s t p q h).1
  have hp : preflight p q = true := by
    simp only [startGate, Bool.and_eq_true] at hg
    exact hg.1
  have ha : allOK (fun r => decide (r ∈ p.refs)) q.refs = true := by
    simp only [preflight, Bool.and_eq_true] at hp
    exact hp.2
  exact of_decide_eq_true (allOK_member (fun r => decide (r ∈ p.refs)) q.refs r ha hr)

theorem begin_consumes (g : Grant) (s t : State) (p : Policy) (q : ReadRequest)
    (h : beginRead g s p q = some t) : t.custody.consumed = true := by
  obtain ⟨_, c, hc, ht⟩ := begin_result g s t p q h
  rw [ht]
  exact claim_consumes g q.request s.custody c hc

def readPlan (s : State) : Option (List String) := s.pending.map Ticket.refs

theorem exact_read_plan (g : Grant) (s t : State) (p : Policy) (q : ReadRequest)
    (h : beginRead g s p q = some t) : readPlan t = some q.refs := by
  obtain ⟨_, _, _, ht⟩ := begin_result g s t p q h
  rw [ht] <;> rfl

-- Summary is opaque; the two checks below must be implemented and qualified.
structure Projection where
  recordRef : String
  subject : String
  fields : List String
  summary : String
  minimized : Bool
  provenanceVerified : Bool
  deriving DecidableEq, Repr

def projectionOK (t : Ticket) (x : Projection) : Bool :=
  (decide (x.subject = t.scope.subject) && x.minimized && x.provenanceVerified) &&
  allOK (fun f => decide (f ∈ t.fields)) x.fields

def batchOK (t : Ticket) (xs : List Projection) : Bool :=
  decide (xs.map Projection.recordRef = t.refs) && allOK (projectionOK t) xs

-- A fresh validity check, not another claim: only the temporary test copy
-- ignores the already-spent bit. The stored custody is never reset.
def fresh (g : Grant) (s : State) (q : ReadRequest) : Bool :=
  s.custody.consumed && eligible g q.request { s.custody with consumed := false }

def finishContext (g : Grant) (s : State) (p : Policy) (q : ReadRequest)
    (t : Ticket) (sink : Sink) : Bool :=
  decide (sink = .privateRecipient) && preflight p q && p.disclosureVerified &&
  decide (t.scope = q.request.scope) && decide (t.refs = q.refs) &&
  decide (t.startedAt ≤ q.request.now) && fresh g s q

def finishGate (g : Grant) (s : State) (p : Policy) (q : ReadRequest)
    (t : Ticket) (sink : Sink) (xs : List Projection) : Bool :=
  finishContext g s p q t sink && (decide (t.fields = p.fields) && batchOK t xs)

def release (g : Grant) (s : State) (p : Policy) (q : ReadRequest)
    (sink : Sink) (xs : List Projection) : Option (List Projection) :=
  match s.pending with
  | none => none
  | some t => if finishGate g s p q t sink xs then some xs else none

def finish (g : Grant) (s : State) (p : Policy) (q : ReadRequest)
    (sink : Sink) (xs : List Projection) : Option (List Projection) × State :=
  (release g s p q sink xs, { s with pending := none })

theorem no_disclosure_authority_denied (g : Grant) (s : State) (p : Policy)
    (q : ReadRequest) (sink : Sink) (xs : List Projection)
    (h : p.disclosureVerified = false) : (finish g s p q sink xs).1 = none := by
  cases hp : s.pending <;> simp [finish, release, hp, finishGate, finishContext, h]

theorem nonprivate_sink_denied (g : Grant) (s : State) (p : Policy)
    (q : ReadRequest) (sink : Sink) (xs : List Projection)
    (h : sink ≠ .privateRecipient) : (finish g s p q sink xs).1 = none := by
  cases hp : s.pending <;> simp [finish, release, hp, finishGate, finishContext, h]

theorem expired_disclosure_denied (g : Grant) (s : State) (p : Policy)
    (q : ReadRequest) (sink : Sink) (xs : List Projection)
    (h : g.expires ≤ q.request.now) : (finish g s p q sink xs).1 = none := by
  cases hp : s.pending <;> simp [finish, release, hp, finishGate, finishContext, fresh, eligible, Nat.not_lt.mpr h]

theorem revoked_disclosure_denied (g : Grant) (s : State) (p : Policy)
    (q : ReadRequest) (sink : Sink) (xs : List Projection)
    (h : s.custody.durableRevoked = true) : (finish g s p q sink xs).1 = none := by
  cases hp : s.pending <;> simp [finish, release, hp, finishGate, finishContext, fresh, eligible, h]

theorem changed_scope_denied (g : Grant) (s : State) (p : Policy)
    (q : ReadRequest) (sink : Sink) (xs : List Projection) (t : Ticket)
    (hp : s.pending = some t) (h : t.scope ≠ q.request.scope) :
    (finish g s p q sink xs).1 = none := by
  simp [finish, release, hp, finishGate, finishContext, h]

theorem incomplete_or_wrong_batch_denied (g : Grant) (s : State) (p : Policy)
    (q : ReadRequest) (sink : Sink) (xs : List Projection) (t : Ticket)
    (hp : s.pending = some t) (h : xs.map Projection.recordRef ≠ t.refs) :
    (finish g s p q sink xs).1 = none := by
  simp [finish, release, hp, finishGate, finishContext, batchOK, h]

theorem finish_gate_required (g : Grant) (s : State) (p : Policy)
    (q : ReadRequest) (sink : Sink) (xs ys : List Projection)
    (h : (finish g s p q sink xs).1 = some ys) :
    ∃ t : Ticket, s.pending = some t ∧ finishGate g s p q t sink xs = true ∧ ys = xs := by
  cases hp : s.pending with
  | none => simp [finish, release, hp] at h
  | some t =>
      by_cases hg : finishGate g s p q t sink xs = true
      · have heq : xs = ys := by simpa [finish, release, hp, hg] using h
        exact ⟨t, by simp [hp], hg, heq.symm⟩
      · simp [finish, release, hp, hg] at h

theorem released_fields_in_scope (g : Grant) (s : State) (p : Policy)
    (q : ReadRequest) (sink : Sink) (xs ys : List Projection)
    (h : (finish g s p q sink xs).1 = some ys) (x : Projection) (hx : x ∈ ys)
    (f : String) (hf : f ∈ x.fields) : f ∈ p.fields := by
  obtain ⟨t, _, hg, heq⟩ := finish_gate_required g s p q sink xs ys h
  simp only [finishGate, Bool.and_eq_true] at hg
  have hfields : t.fields = p.fields := of_decide_eq_true hg.2.1
  have hb := hg.2.2
  simp only [batchOK, Bool.and_eq_true] at hb
  have hx' : x ∈ xs := by simpa only [heq] using hx
  have hxok := allOK_member (projectionOK t) xs x hb.2 hx'
  simp only [projectionOK, Bool.and_eq_true] at hxok
  have hmem : f ∈ t.fields := of_decide_eq_true (allOK_member (fun f => decide (f ∈ t.fields)) x.fields f hxok.2 hf)
  rw [hfields] at hmem
  exact hmem

theorem finish_preserves_custody (g : Grant) (s : State) (p : Policy)
    (q : ReadRequest) (sink : Sink) (xs : List Projection) :
    (finish g s p q sink xs).2.custody = s.custody := by rfl

theorem no_repeat_disclosure (g : Grant) (s : State) (p p' : Policy)
    (q q' : ReadRequest) (sink sink' : Sink) (xs xs' : List Projection) :
    (finish g (finish g s p q sink xs).2 p' q' sink' xs').1 = none := by rfl

theorem finish_cannot_restore_read (g : Grant) (s t : State) (p p' : Policy)
    (q q' : ReadRequest) (sink : Sink) (xs : List Projection)
    (h : beginRead g s p q = some t) :
    beginRead g (finish g t p q sink xs).2 p' q' = none := by
  have hc := begin_consumes g s t p q h
  have hd : claim g q'.request (finish g t p q sink xs).2.custody = none := by
    apply consumed_denied
    rw [finish_preserves_custody]
    exact hc
  simp [beginRead, hd]

-- Synthetic fixture; not a real user, signed receipt, storage or disclosure.
private def sampleScope : Scope := ⟨"release", "req", "payload", "subject", "recipient", "purpose", "runtime", 1, "memory.read", "summary"⟩
private def sampleGrant : Grant := ⟨sampleScope, 0, 10, true, true, true⟩
private def samplePolicy : Policy := ⟨sampleScope, ["r"], ["summary"], true, true, true, true⟩
private def sampleRequest : ReadRequest := ⟨⟨sampleScope, 1⟩, .privatePerson, some "subject", ["r"]⟩
private def sampleState : State := ⟨⟨true, true, false, false, false⟩, none⟩
private def sampleProjection : Projection := ⟨"r", "subject", ["summary"], "synthetic", true, true⟩
private def samplePending : State := (beginRead sampleGrant sampleState samplePolicy sampleRequest).getD sampleState

theorem fixture_authorized_summary :
    (finish sampleGrant samplePending samplePolicy sampleRequest .privateRecipient [sampleProjection]).1 = some [sampleProjection] := by decide

theorem fixture_rejects_unexpected_field :
    (finish sampleGrant samplePending samplePolicy sampleRequest .privateRecipient
      [{ sampleProjection with fields := ["raw"] }]).1 = none := by decide

end ALLIS.ProductionClosure.Conversation
