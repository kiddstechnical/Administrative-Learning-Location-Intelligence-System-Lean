import ALLIS.Computational.CognitiveComposition

/-! Prospective two-pathway composition. The historical sources do not specify
an implemented chirality operator. Typed exchange below is a mathematical
candidate relationship, not a claim that the runtime implements it. Receipt
integrity, producer qualification and authority are external evidence. -/
namespace ALLIS.Computational.DualCortex
open CognitiveComposition
open ALLIS.ProductionClosure

inductive Side where
  | left | right
  deriving DecidableEq, Repr

structure PathReceipt (s : Side) where
  interaction : InteractionKey
  inputPacketRef : String
  producerRef : String
  outputRef : String
  deriving DecidableEq, Repr

structure PathOutput (s : Side) (X : Type) where
  receipt : PathReceipt s
  value : X

structure PathEvidence (s : Side) where
  bound : PathReceipt s
  qualification : HilbertFoundations.Qualification
  permission : HilbertFoundations.Permissions
  transformQualified : Bool
  referenceVerified : Bool

def pathGate {s : Side} {X : Type} (k : InteractionKey) (ref : String)
    (o : PathOutput s X) (e : PathEvidence s) : Bool :=
  (decide (o.receipt.interaction = k) && decide (o.receipt.inputPacketRef = ref) &&
    decide (e.bound = o.receipt)) &&
  (HilbertFoundations.contextReady e.qualification e.permission &&
    e.transformQualified && e.referenceVerified)

structure PairOutput (L R : Type) where
  left : PathOutput .left L
  right : PathOutput .right R

structure RejoinEvidence where
  bound : InteractionKey
  packetRef : String
  packetReferenceVerified : Bool
  rejoinAuthorized : Bool

structure Joined (L R : Type) where
  interaction : InteractionKey
  inputPacketRef : String
  outputs : PairOutput L R

def rejoinGate {A B C L R : Type} (active : Cutover.ConfigKey)
    (p : Packet A B C) (ref : String) (o : PairOutput L R)
    (l : PathEvidence .left) (r : PathEvidence .right) (e : RejoinEvidence) : Bool :=
  (decide (p.interaction.config = active) && decide (e.bound = p.interaction) &&
    decide (e.packetRef = ref) && e.packetReferenceVerified && e.rejoinAuthorized) &&
  (pathGate p.interaction ref o.left l && pathGate p.interaction ref o.right r)

-- This requires a successfully assembled R10 packet, not merely a caller-built packet.
def rejoin {A B C L R : Type} (active : Cutover.ConfigKey) (k : InteractionKey)
    (i : Inputs A B C) (stages : EvidenceSet) (a : AssemblyEvidence)
    (ref : String) (o : PairOutput L R) (l : PathEvidence .left)
    (r : PathEvidence .right) (e : RejoinEvidence) : Option (Joined L R) :=
  match assemble active k i stages a with
  | none => none
  | some p => if rejoinGate active p ref o l r e then some ⟨p.interaction, ref, o⟩ else none

theorem path_exact_binding {s : Side} {X : Type} (k : InteractionKey) (ref : String)
    (o : PathOutput s X) (e : PathEvidence s) (h : pathGate k ref o e = true) :
    o.receipt.interaction = k ∧ o.receipt.inputPacketRef = ref ∧ e.bound = o.receipt := by
  simp only [pathGate, Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1, of_decide_eq_true h.1.1.2, of_decide_eq_true h.1.2⟩

theorem path_context_required {s : Side} {X : Type} (k : InteractionKey) (ref : String)
    (o : PathOutput s X) (e : PathEvidence s) (h : pathGate k ref o e = true) :
    HilbertFoundations.contextReady e.qualification e.permission = true := by
  simp only [pathGate, Bool.and_eq_true] at h
  exact h.2.1.1

theorem wrong_input_denied {s : Side} {X : Type} (k : InteractionKey) (ref : String)
    (o : PathOutput s X) (e : PathEvidence s) (h : o.receipt.inputPacketRef ≠ ref) :
    pathGate k ref o e = false := by
  simp [pathGate, h]

theorem unqualified_transform_denied {s : Side} {X : Type} (k : InteractionKey) (ref : String)
    (o : PathOutput s X) (e : PathEvidence s) (h : e.transformQualified = false) :
    pathGate k ref o e = false := by
  simp [pathGate, h]

theorem both_paths_required {A B C L R : Type} (active : Cutover.ConfigKey)
    (p : Packet A B C) (ref : String) (o : PairOutput L R)
    (l : PathEvidence .left) (r : PathEvidence .right) (e : RejoinEvidence)
    (h : rejoinGate active p ref o l r e = true) :
    pathGate p.interaction ref o.left l = true ∧ pathGate p.interaction ref o.right r = true := by
  simp only [rejoinGate, Bool.and_eq_true] at h
  exact h.2

theorem joined_requires_assembly {A B C L R : Type} (active : Cutover.ConfigKey)
    (k : InteractionKey) (i : Inputs A B C) (stages : EvidenceSet) (a : AssemblyEvidence)
    (ref : String) (o : PairOutput L R) (l : PathEvidence .left) (r : PathEvidence .right)
    (e : RejoinEvidence) (j : Joined L R) (h : rejoin active k i stages a ref o l r e = some j) :
    ∃ p : Packet A B C, assemble active k i stages a = some p ∧
      rejoinGate active p ref o l r e = true ∧ j = ⟨p.interaction, ref, o⟩ := by
  cases hp : assemble active k i stages a with
  | none => simp [rejoin, hp] at h
  | some p =>
    by_cases hg : rejoinGate active p ref o l r e = true
    · have hj : (⟨p.interaction, ref, o⟩ : Joined L R) = j := by
        simpa [rejoin, hp, hg] using h
      exact ⟨p, rfl, hg, hj.symm⟩
    · simp [rejoin, hp, hg] at h

theorem joined_exact_paths {A B C L R : Type} (active : Cutover.ConfigKey)
    (k : InteractionKey) (i : Inputs A B C) (stages : EvidenceSet) (a : AssemblyEvidence)
    (ref : String) (o : PairOutput L R) (l : PathEvidence .left) (r : PathEvidence .right)
    (e : RejoinEvidence) (j : Joined L R) (h : rejoin active k i stages a ref o l r e = some j) :
    j.interaction = k ∧ j.inputPacketRef = ref ∧ j.outputs = o ∧
      j.outputs.left.receipt.interaction = k ∧ j.outputs.right.receipt.interaction = k ∧
      j.outputs.left.receipt.inputPacketRef = ref ∧ j.outputs.right.receipt.inputPacketRef = ref := by
  obtain ⟨p, hp, hg, hj⟩ := joined_requires_assembly active k i stages a ref o l r e j h
  have hk : p.interaction = k := (assembled_exact_interactions active k i stages a p hp).1
  have hs := both_paths_required active p ref o l r e hg
  have hl := path_exact_binding p.interaction ref o.left l hs.1
  have hr := path_exact_binding p.interaction ref o.right r hs.2
  rw [hj]
  exact ⟨hk, rfl, rfl, hl.1.trans hk, hr.1.trans hk, hl.2.1, hr.2.1⟩

theorem failed_assembly_denies_rejoin {A B C L R : Type} (active : Cutover.ConfigKey)
    (k : InteractionKey) (i : Inputs A B C) (stages : EvidenceSet) (a : AssemblyEvidence)
    (ref : String) (o : PairOutput L R) (l : PathEvidence .left) (r : PathEvidence .right)
    (e : RejoinEvidence) (h : assemble active k i stages a = none) :
    rejoin active k i stages a ref o l r e = none := by
  simp [rejoin, h]

theorem missing_rejoin_authority_denied {A B C L R : Type} (active : Cutover.ConfigKey)
    (k : InteractionKey) (i : Inputs A B C) (stages : EvidenceSet) (a : AssemblyEvidence)
    (ref : String) (o : PairOutput L R) (l : PathEvidence .left) (r : PathEvidence .right)
    (e : RejoinEvidence) (h : e.rejoinAuthorized = false) :
    rejoin active k i stages a ref o l r e = none := by
  cases hp : assemble active k i stages a <;> simp [rejoin, hp, rejoinGate, h]

theorem stale_configuration_denies_rejoin {A B C L R : Type} (active : Cutover.ConfigKey)
    (k : InteractionKey) (i : Inputs A B C) (stages : EvidenceSet) (a : AssemblyEvidence)
    (ref : String) (o : PairOutput L R) (l : PathEvidence .left) (r : PathEvidence .right)
    (e : RejoinEvidence) (h : k.config ≠ active) :
    rejoin active k i stages a ref o l r e = none := by
  exact failed_assembly_denies_rejoin active k i stages a ref o l r e
    (stale_configuration_denied active k i stages a h)

-- An abstract typed exchange, not an assertion of implemented geometric chirality.
def exchange {L R : Type} (p : L × R) : R × L := (p.2, p.1)

theorem exchange_twice {L R : Type} (p : L × R) : exchange (exchange p) = p := by
  cases p
  rfl

theorem exchange_injective {L R : Type} (p q : L × R) (h : exchange p = exchange q) : p = q := by
  calc
    p = exchange (exchange p) := (exchange_twice p).symm
    _ = exchange (exchange q) := congrArg (fun x : R × L => exchange x) h
    _ = q := exchange_twice q

-- If two abstract transformations are assigned to the two paths, swapping the
-- carriers also swaps which transformation is applied. This does not require linearity.
theorem exchange_naturality {L R U V : Type} (f : L → U) (g : R → V) (p : L × R) :
    exchange (f p.1, g p.2) = (g (exchange p).1, f (exchange p).2) := by
  rfl

-- Fixed points of exchange on identical carriers are exactly diagonal pairs.
theorem exchange_fixed_iff {X : Type} (x y : X) : exchange (x, y) = (x, y) ↔ x = y := by
  constructor
  · intro h
    exact (congrArg Prod.fst h).symm
  · intro h
    subst y
    rfl

end ALLIS.Computational.DualCortex
