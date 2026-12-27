import ALLIS.Computational.HilbertFoundations
import ALLIS.ProductionClosure.Cutover

/-! Prospective GBIM belief revision model, not the recovered interaction
provenance chain or a claim of actual GBIM schema/algorithm correspondence.
One fixed spatially grounded belief key, newest-first retained history,
serialized atomic transitions and trustworthy reference/authority evidence.
A recorded assertion is not a theorem of its truth. -/
namespace ALLIS.Computational.GBIM
open HilbertFoundations
open ALLIS.ProductionClosure

structure BeliefKey where
  subject : String
  propositionRef : String
  spatialRef : String
  deriving DecidableEq, Repr

inductive Disposition where
  | asserted | retracted
  deriving DecidableEq, Repr

structure Revision where
  key : BeliefKey
  number : Nat
  predecessor : Option String
  digest : String
  evidenceRef : String
  recordedAt : Nat
  disposition : Disposition
  deriving DecidableEq, Repr

structure Ledger where
  key : BeliefKey
  history : List Revision
  deriving Repr

def headDigest (s : Ledger) : Option String :=
  s.history.head?.map (fun r => r.digest)

structure WriteEvidence where
  bound : Revision
  config : Cutover.ConfigKey
  qualification : Qualification
  permissions : Permissions
  spatialVerified : Bool
  referenceVerified : Bool
  writeAuthorized : Bool
  notRevoked : Bool

-- The predecessor is derived from retained state, not selected by authority.
def admissionGate (active : Cutover.ConfigKey) (s : Ledger) (r : Revision)
    (e : WriteEvidence) : Bool :=
  (decide (r.key = s.key) && decide (r.number = s.history.length) &&
    decide (r.predecessor = headDigest s)) &&
  (decide (r.digest ≠ "") && decide (r.evidenceRef ≠ "") &&
    decide (r.key.spatialRef ≠ "")) &&
  (decide (e.bound = r) && decide (e.config = active)) &&
  (persistReady e.qualification e.permissions && e.spatialVerified &&
    e.referenceVerified && e.writeAuthorized && e.notRevoked)

def step (active : Cutover.ConfigKey) (s : Ledger) (r : Revision)
    (e : WriteEvidence) : Ledger :=
  if admissionGate active s r e then {s with history := r :: s.history} else s

structure Attempt where
  active : Cutover.ConfigKey
  revision : Revision
  evidence : WriteEvidence

def trace (s : Ledger) : List Attempt → Ledger
  | [] => s
  | a :: rest => trace (step a.active s a.revision a.evidence) rest

-- Contextual use is a separate operation, bound to the currently retained head.
structure ReadEvidence where
  bound : Revision
  config : Cutover.ConfigKey
  qualification : Qualification
  permissions : Permissions
  exactReadAuthorized : Bool
  referenceVerified : Bool
  notRevoked : Bool

def contextGate (active : Cutover.ConfigKey) (r : Revision) (e : ReadEvidence) : Bool :=
  decide (e.bound = r) && decide (e.config = active) &&
  decide (r.disposition = .asserted) && contextReady e.qualification e.permissions &&
  e.permissions.retrieve && e.exactReadAuthorized && e.referenceVerified && e.notRevoked

def readCurrent (active : Cutover.ConfigKey) (s : Ledger) (e : ReadEvidence) : Option Revision :=
  match s.history with
  | [] => none
  | r :: _ => if contextGate active r e then some r else none

theorem admitted_exact_lineage (active : Cutover.ConfigKey) (s : Ledger) (r : Revision)
    (e : WriteEvidence) (h : admissionGate active s r e = true) :
    r.key = s.key ∧ r.number = s.history.length ∧ r.predecessor = headDigest s := by
  simp [admissionGate, Bool.and_eq_true] at h
  tauto

theorem wrong_predecessor_denied (active : Cutover.ConfigKey) (s : Ledger) (r : Revision)
    (e : WriteEvidence) (h : r.predecessor ≠ headDigest s) : step active s r e = s := by
  simp [step, admissionGate, h]

theorem wrong_revision_denied (active : Cutover.ConfigKey) (s : Ledger) (r : Revision)
    (e : WriteEvidence) (h : r.number ≠ s.history.length) : step active s r e = s := by
  simp [step, admissionGate, h]

theorem wrong_key_denied (active : Cutover.ConfigKey) (s : Ledger) (r : Revision)
    (e : WriteEvidence) (h : r.key ≠ s.key) : step active s r e = s := by
  simp [step, admissionGate, h]

theorem ungrounded_denied (active : Cutover.ConfigKey) (s : Ledger) (r : Revision)
    (e : WriteEvidence) (h : e.spatialVerified = false) : step active s r e = s := by
  simp [step, admissionGate, h]

theorem evidence_substitution_denied (active : Cutover.ConfigKey) (s : Ledger) (r : Revision)
    (e : WriteEvidence) (h : e.bound ≠ r) : step active s r e = s := by
  simp [step, admissionGate, h]

theorem stale_write_denied (active : Cutover.ConfigKey) (s : Ledger) (r : Revision)
    (e : WriteEvidence) (h : e.config ≠ active) : step active s r e = s := by
  simp [step, admissionGate, h]

theorem revoked_write_denied (active : Cutover.ConfigKey) (s : Ledger) (r : Revision)
    (e : WriteEvidence) (h : e.notRevoked = false) : step active s r e = s := by
  simp [step, admissionGate, h]

theorem unauthorized_write_denied (active : Cutover.ConfigKey) (s : Ledger) (r : Revision)
    (e : WriteEvidence) (h : e.writeAuthorized = false) : step active s r e = s := by
  simp [step, admissionGate, h]

theorem accepted_append (active : Cutover.ConfigKey) (s : Ledger) (r : Revision)
    (e : WriteEvidence) (h : admissionGate active s r e = true) :
    (step active s r e).history = r :: s.history := by
  simp [step, h]

theorem step_key (active : Cutover.ConfigKey) (s : Ledger) (r : Revision)
    (e : WriteEvidence) : (step active s r e).key = s.key := by
  by_cases h : admissionGate active s r e = true <;> simp [step, h]

theorem step_retains_history (active : Cutover.ConfigKey) (s : Ledger) (r old : Revision)
    (e : WriteEvidence) (h : old ∈ s.history) : old ∈ (step active s r e).history := by
  by_cases hg : admissionGate active s r e = true
  · rw [accepted_append active s r e hg]
    exact List.mem_cons_of_mem r h
  · simpa [step, hg] using h

theorem trace_retains_history (s : Ledger) (es : List Attempt) (old : Revision)
    (h : old ∈ s.history) : old ∈ (trace s es).history := by
  induction es generalizing s with
  | nil => exact h
  | cons a es ih =>
    change old ∈ (trace (step a.active s a.revision a.evidence) es).history
    exact ih _ (step_retains_history a.active s a.revision old a.evidence h)

theorem trace_key (s : Ledger) (es : List Attempt) : (trace s es).key = s.key := by
  induction es generalizing s with
  | nil => rfl
  | cons a es ih =>
    change (trace (step a.active s a.revision a.evidence) es).key = s.key
    exact (ih _).trans (step_key a.active s a.revision a.evidence)

theorem no_immediate_revision_replay (active : Cutover.ConfigKey) (s : Ledger)
    (r : Revision) (e : WriteEvidence) (h : admissionGate active s r e = true) :
    step active (step active s r e) r e = step active s r e := by
  apply wrong_revision_denied
  rw [accepted_append active s r e h]
  have hn := (admitted_exact_lineage active s r e h).2.1
  rw [hn]
  simp

theorem retracted_not_read (active : Cutover.ConfigKey) (r : Revision) (e : ReadEvidence)
    (h : r.disposition = .retracted) : contextGate active r e = false := by
  simp [contextGate, h]

theorem independent_read_authority (active : Cutover.ConfigKey) (r : Revision)
    (e : ReadEvidence) (h : e.exactReadAuthorized = false) : contextGate active r e = false := by
  simp [contextGate, h]

theorem read_exact_current (active : Cutover.ConfigKey) (s : Ledger) (e : ReadEvidence)
    (r : Revision) (h : readCurrent active s e = some r) :
    s.history.head? = some r ∧ contextGate active r e = true := by
  cases hs : s.history with
  | nil => simp [readCurrent, hs] at h
  | cons x xs =>
    by_cases hg : contextGate active x e = true
    · have he : x = r := by simpa [readCurrent, hs, hg] using h
      subst r
      exact ⟨rfl, hg⟩
    · simp [readCurrent, hs, hg] at h

theorem step_length_monotone (active : Cutover.ConfigKey) (s : Ledger) (r : Revision)
    (e : WriteEvidence) : s.history.length ≤ (step active s r e).history.length := by
  by_cases h : admissionGate active s r e = true
  · rw [accepted_append active s r e h]
    simp
  · simp [step, h]

theorem trace_length_monotone (s : Ledger) (es : List Attempt) :
    s.history.length ≤ (trace s es).history.length := by
  induction es generalizing s with
  | nil => exact Nat.le_refl _
  | cons a es ih =>
    change s.history.length ≤ (trace (step a.active s a.revision a.evidence) es).history.length
    exact Nat.le_trans (step_length_monotone a.active s a.revision a.evidence) (ih _)

theorem no_replay_after_trace (active later : Cutover.ConfigKey) (s : Ledger)
    (r : Revision) (e eLater : WriteEvidence) (es : List Attempt)
    (h : admissionGate active s r e = true) :
    step later (trace (step active s r e) es) r eLater = trace (step active s r e) es := by
  apply wrong_revision_denied
  have hlen := trace_length_monotone (step active s r e) es
  rw [accepted_append active s r e h] at hlen
  have hn := (admitted_exact_lineage active s r e h).2.1
  simp only [List.length_cons] at hlen
  omega

end ALLIS.Computational.GBIM
