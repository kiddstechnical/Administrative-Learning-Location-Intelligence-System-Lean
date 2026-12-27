import ALLIS.Computational.HilbertFoundations
import ALLIS.ProductionClosure.Cutover

/-! Prospective typed three-component boundary of the historical cognition
request, not the full nine-field request or the stage/evaluate/emit lifecycle.
Exact references are opaque; authentication, semantic equivalence, reference
integrity, authority and source/runtime evidence are trusted inputs. No
assumption of vector, linear, or tensor semantics for component payloads. -/
namespace ALLIS.Computational.CognitiveComposition
open HilbertFoundations
open ALLIS.ProductionClosure

inductive Component where
  | prefrontal | iContainers | psychology
  deriving DecidableEq, Repr

structure InteractionKey where
  interactionId : String
  subject : String
  messageDigest : String
  config : Cutover.ConfigKey
  deriving DecidableEq, Repr

structure Receipt (c : Component) where
  interaction : InteractionKey
  producerRef : String
  payloadDigest : String
  deriving DecidableEq, Repr

structure Output (c : Component) (A : Type) where
  receipt : Receipt c
  value : A

structure Evidence (c : Component) where
  bound : Receipt c
  qualification : Qualification
  permission : Permissions
  historicalContractMatched : Bool
  payloadReferenceVerified : Bool

-- The type index prevents exchanging outputs from different component classes.
def stageGate {c : Component} {A : Type} (k : InteractionKey)
    (o : Output c A) (e : Evidence c) : Bool :=
  (decide (o.receipt.interaction = k) && decide (e.bound = o.receipt)) &&
  (contextReady e.qualification e.permission && e.historicalContractMatched &&
    e.payloadReferenceVerified)

structure AssemblyEvidence where
  bound : InteractionKey
  serverIdentityVerified : Bool
  assemblyAuthorized : Bool

structure Inputs (A B C : Type) where
  prefrontal : Output .prefrontal A
  iContainers : Output .iContainers B
  psychology : Output .psychology C

structure EvidenceSet where
  prefrontal : Evidence .prefrontal
  iContainers : Evidence .iContainers
  psychology : Evidence .psychology

structure Packet (A B C : Type) where
  interaction : InteractionKey
  stages : Inputs A B C

def assemblyGate {A B C : Type} (active : Cutover.ConfigKey) (k : InteractionKey)
    (i : Inputs A B C) (e : EvidenceSet) (a : AssemblyEvidence) : Bool :=
  (decide (k.config = active) && decide (a.bound = k) &&
    a.serverIdentityVerified && a.assemblyAuthorized) &&
  (stageGate k i.prefrontal e.prefrontal &&
    stageGate k i.iContainers e.iContainers && stageGate k i.psychology e.psychology)

def assemble {A B C : Type} (active : Cutover.ConfigKey) (k : InteractionKey)
    (i : Inputs A B C) (e : EvidenceSet) (a : AssemblyEvidence) : Option (Packet A B C) :=
  if assemblyGate active k i e a then some ⟨k, i⟩ else none

theorem stage_exact_binding {c : Component} {A : Type} (k : InteractionKey)
    (o : Output c A) (e : Evidence c) (h : stageGate k o e = true) :
    o.receipt.interaction = k ∧ e.bound = o.receipt := by
  simp only [stageGate, Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1, of_decide_eq_true h.1.2⟩

theorem stage_context_required {c : Component} {A : Type} (k : InteractionKey)
    (o : Output c A) (e : Evidence c) (h : stageGate k o e = true) :
    contextReady e.qualification e.permission = true := by
  simp only [stageGate, Bool.and_eq_true] at h
  exact h.2.1.1

theorem stage_unmatched_contract_denied {c : Component} {A : Type} (k : InteractionKey)
    (o : Output c A) (e : Evidence c) (h : e.historicalContractMatched = false) :
    stageGate k o e = false := by
  simp [stageGate, h]

theorem stage_unverified_reference_denied {c : Component} {A : Type} (k : InteractionKey)
    (o : Output c A) (e : Evidence c) (h : e.payloadReferenceVerified = false) :
    stageGate k o e = false := by
  simp [stageGate, h]

theorem stage_wrong_interaction_denied {c : Component} {A : Type} (k : InteractionKey)
    (o : Output c A) (e : Evidence c) (h : o.receipt.interaction ≠ k) :
    stageGate k o e = false := by
  simp [stageGate, h]

theorem stage_wrong_receipt_denied {c : Component} {A : Type} (k : InteractionKey)
    (o : Output c A) (e : Evidence c) (h : e.bound ≠ o.receipt) :
    stageGate k o e = false := by
  simp [stageGate, h]

theorem stage_missing_use_authority {c : Component} {A : Type} (k : InteractionKey)
    (o : Output c A) (e : Evidence c) (h : e.permission.contextualUse = false) :
    stageGate k o e = false := by
  simp [stageGate, contextual_authority_required e.qualification e.permission h]

theorem assemble_result {A B C : Type} (active : Cutover.ConfigKey) (k : InteractionKey)
    (i : Inputs A B C) (e : EvidenceSet) (a : AssemblyEvidence) (p : Packet A B C)
    (h : assemble active k i e a = some p) :
    assemblyGate active k i e a = true ∧ p = ⟨k, i⟩ := by
  by_cases hg : assemblyGate active k i e a = true
  · have hp : (⟨k, i⟩ : Packet A B C) = p := by
      simpa [assemble, hg] using h
    exact ⟨hg, hp.symm⟩
  · simp [assemble, hg] at h

theorem assembly_all_stages {A B C : Type} (active : Cutover.ConfigKey) (k : InteractionKey)
    (i : Inputs A B C) (e : EvidenceSet) (a : AssemblyEvidence)
    (h : assemblyGate active k i e a = true) :
    stageGate k i.prefrontal e.prefrontal = true ∧
    stageGate k i.iContainers e.iContainers = true ∧
    stageGate k i.psychology e.psychology = true := by
  simp only [assemblyGate, Bool.and_eq_true] at h
  exact ⟨h.2.1.1, h.2.1.2, h.2.2⟩

theorem assembled_exact_interactions {A B C : Type} (active : Cutover.ConfigKey)
    (k : InteractionKey) (i : Inputs A B C) (e : EvidenceSet) (a : AssemblyEvidence)
    (p : Packet A B C) (h : assemble active k i e a = some p) :
    p.interaction = k ∧ p.stages.prefrontal.receipt.interaction = k ∧
    p.stages.iContainers.receipt.interaction = k ∧ p.stages.psychology.receipt.interaction = k := by
  have hr := assemble_result active k i e a p h
  have hs := assembly_all_stages active k i e a hr.1
  rw [hr.2]
  exact ⟨rfl, (stage_exact_binding k i.prefrontal e.prefrontal hs.1).1,
    (stage_exact_binding k i.iContainers e.iContainers hs.2.1).1,
    (stage_exact_binding k i.psychology e.psychology hs.2.2).1⟩

theorem assembled_payloads_exact {A B C : Type} (active : Cutover.ConfigKey)
    (k : InteractionKey) (i : Inputs A B C) (e : EvidenceSet) (a : AssemblyEvidence)
    (p : Packet A B C) (h : assemble active k i e a = some p) :
    p.stages.prefrontal.value = i.prefrontal.value ∧
    p.stages.iContainers.value = i.iContainers.value ∧
    p.stages.psychology.value = i.psychology.value := by
  rw [(assemble_result active k i e a p h).2] <;> exact ⟨rfl, rfl, rfl⟩

-- Exact successful packet assembly cannot collapse two distinct stage tuples.
theorem assembly_injective_on_success {A B C : Type} (active : Cutover.ConfigKey)
    (k : InteractionKey) (i j : Inputs A B C) (e f : EvidenceSet) (a b : AssemblyEvidence)
    (p : Packet A B C) (h : assemble active k i e a = some p)
    (hj : assemble active k j f b = some p) : i = j := by
  have hi := (assemble_result active k i e a p h).2
  have hk := (assemble_result active k j f b p hj).2
  exact congrArg (fun x : Packet A B C => x.stages) (hi.symm.trans hk)

theorem stale_configuration_denied {A B C : Type} (active : Cutover.ConfigKey)
    (k : InteractionKey) (i : Inputs A B C) (e : EvidenceSet) (a : AssemblyEvidence)
    (h : k.config ≠ active) : assemble active k i e a = none := by
  simp [assemble, assemblyGate, h]

theorem unverified_identity_denied {A B C : Type} (active : Cutover.ConfigKey)
    (k : InteractionKey) (i : Inputs A B C) (e : EvidenceSet) (a : AssemblyEvidence)
    (h : a.serverIdentityVerified = false) : assemble active k i e a = none := by
  simp [assemble, assemblyGate, h]

theorem absent_assembly_authority_denied {A B C : Type} (active : Cutover.ConfigKey)
    (k : InteractionKey) (i : Inputs A B C) (e : EvidenceSet) (a : AssemblyEvidence)
    (h : a.assemblyAuthorized = false) : assemble active k i e a = none := by
  simp [assemble, assemblyGate, h]

theorem wrong_assembly_binding_denied {A B C : Type} (active : Cutover.ConfigKey)
    (k : InteractionKey) (i : Inputs A B C) (e : EvidenceSet) (a : AssemblyEvidence)
    (h : a.bound ≠ k) : assemble active k i e a = none := by
  simp [assemble, assemblyGate, h]

theorem any_failed_stage_denies_assembly {A B C : Type} (active : Cutover.ConfigKey)
    (k : InteractionKey) (i : Inputs A B C) (e : EvidenceSet) (a : AssemblyEvidence)
    (h : stageGate k i.prefrontal e.prefrontal = false ∨
      stageGate k i.iContainers e.iContainers = false ∨ stageGate k i.psychology e.psychology = false) :
    assemble active k i e a = none := by
  rcases h with h | h | h <;> simp [assemble, assemblyGate, h]

-- Stage assembly is not the independent JCP authorization boundary.
theorem assembly_not_jcp_authority {A B C : Type} (active : Cutover.ConfigKey)
    (k : InteractionKey) (i : Inputs A B C) (e : EvidenceSet) (a : AssemblyEvidence)
    (_h : assemblyGate active k i e a = true) (q : Qualification) (p : Permissions)
    (f v : Bool) (hp : p.jcpAdmission = false) : jcpReady q p f v = false := by
  exact jcp_authority_required q p f v hp

-- Same payload can occur in two different interaction contexts; payload equality
-- alone does not imply that the second stage is eligible for the first request.
theorem equal_payload_not_cross_request {c : Component} {A : Type}
    (k : InteractionKey) (o other : Output c A) (e : Evidence c)
    (_same : o.value = other.value) (h : other.receipt.interaction ≠ k) :
    stageGate k other e = false := by
  exact stage_wrong_interaction_denied k other e h

end ALLIS.Computational.CognitiveComposition
