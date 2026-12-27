import ALLIS.Computational.HilbertFoundations

/-!
H_people: a Hilbert space of people's private memories.

Written for release R0222 after it went live. It is built on the owner's own
`HilbertFoundations`: the 384-dimensional carrier, `Observation .hPeople`,
`Qualification` and `Permissions`.

The choice made here: each person has their own 384-dimensional part, and
H_people is all of those parts side by side, with the usual Euclidean geometry.
Two people's memories can then never overlap, whatever they say.

This is a specification. The running system stores private memories as records
with permissions, not as one vector of this space. Nothing here proves that the
running programs follow these rules, and nothing here grants a permission.
-/
namespace ALLIS.HPeople

open ALLIS.Computational.HilbertFoundations

noncomputable section

/-- One 384-dimensional part for each person. -/
abbrev Space (Person : Type) [Fintype Person] : Type :=
  PiLp 2 (fun _ : Person => Carrier)

variable {Person : Type} [Fintype Person]

/-! ## It is a Hilbert space -/

/-- Every Cauchy sequence of states has a limit in H_people. -/
theorem space_complete : CompleteSpace (Space Person) := by
  infer_instance

/-- The inner product is the sum of each person's own inner product. -/
theorem inner_is_sum_over_people (x y : Space Person) :
    inner ℝ x y = ∑ p, inner ℝ (x p) (y p) :=
  PiLp.inner_apply x y

/-- The squared length is the sum of each person's own squared length. -/
theorem norm_sq_is_sum_over_people (x : Space Person) :
    ‖x‖ ^ 2 = ∑ p, ‖x p‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : Person => Carrier) x

/-- Reading off every person's part loses nothing. -/
def allParts : Space Person ≃ₗ[ℝ] (Person → Carrier) where
  toFun x := x.ofLp
  invFun f := WithLp.toLp 2 f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- 384 dimensions for every person. -/
theorem dimension : Module.finrank ℝ (Space Person) = Fintype.card Person * 384 := by
  rw [(allParts (Person := Person)).finrank_eq, Module.finrank_pi_fintype]
  simp only [ALLIS.H384Candidate.finrank_eq_384, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- A state is known completely once every person's part is known. -/
theorem parts_determine_state (x y : Space Person) (h : ∀ p, x p = y p) : x = y :=
  PiLp.ext h

/-! ## Each person's part is separate -/

variable [DecidableEq Person]

/-- Give one person's part a new value and touch nothing else. -/
def setPart (p : Person) (v : Carrier) (x : Space Person) : Space Person :=
  WithLp.toLp 2 (Function.update (fun q => (x q : Carrier)) p v)

theorem setPart_own (p : Person) (v : Carrier) (x : Space Person) : (setPart p v x) p = v := by
  first
    | exact Function.update_self (β := fun _ : Person => Carrier) p v _
    | simp only [setPart, Function.update_self]
    | simp [setPart]

theorem setPart_other (p q : Person) (h : q ≠ p) (v : Carrier) (x : Space Person) :
    (setPart p v x) q = x q := by
  first
    | exact Function.update_of_ne (β := fun _ : Person => Carrier) h v _
    | simp only [setPart, Function.update_of_ne h]
    | simp [setPart, h]

/-- One person's memory vector, with every other part empty. -/
def place (p : Person) (v : Carrier) : Space Person := setPart p v 0

theorem place_own (p : Person) (v : Carrier) : (place p v) p = v := setPart_own p v 0

theorem place_other (p q : Person) (h : q ≠ p) (v : Carrier) : (place p v) q = 0 :=
  setPart_other p q h v 0

/-- Two different people's memories are always at right angles. -/
theorem people_orthogonal (p q : Person) (h : p ≠ q) (v w : Carrier) :
    inner ℝ (place p v) (place q w) = 0 := by
  rw [inner_is_sum_over_people]
  refine Finset.sum_eq_zero ?_
  intro r _
  by_cases hr : r = p
  · have hw : (place q w) r = 0 := place_other q r (fun hq => h (hr.symm.trans hq)) w
    rw [hw, inner_zero_right]
  · have hv : (place p v) r = 0 := place_other p r hr v
    rw [hv, inner_zero_left]

/-- Placing a memory does not change its length. -/
theorem place_keeps_length (p : Person) (v : Carrier) : ‖place p v‖ = ‖v‖ := by
  have hs : ‖place p v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_is_sum_over_people, Finset.sum_eq_single p]
    · rw [place_own]
    · intro r _ hr
      have hv : (place p v) r = 0 := place_other p r hr v
      rw [hv, norm_zero]
      norm_num
    · intro hp
      exact absurd (Finset.mem_univ p) hp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

/-- One saved memory: whose it is, and the owner's typed H_people observation. -/
structure Memory (Person : Type) where
  owner : Person
  observation : Observation .hPeople Carrier

/-- Saving adds the memory to its owner's part. -/
def save (m : Memory Person) (x : Space Person) : Space Person :=
  setPart m.owner ((x m.owner : Carrier) + m.observation.value) x

/-- Forgetting empties one person's part. -/
def forget (p : Person) (x : Space Person) : Space Person := setPart p 0 x

theorem saving_changes_only_the_owner (m : Memory Person) (q : Person) (h : q ≠ m.owner)
    (x : Space Person) : (save m x) q = x q :=
  setPart_other m.owner q h _ x

theorem forgetting_empties_the_part (p : Person) (x : Space Person) : (forget p x) p = 0 :=
  setPart_own p 0 x

theorem forgetting_leaves_everyone_else (p q : Person) (h : q ≠ p) (x : Space Person) :
    (forget p x) q = x q :=
  setPart_other p q h 0 x

/-! ## Nothing is read without permission -/

/-- One request to read a private part, with the owner's permission as it stands now. -/
structure Request (Person : Type) where
  reader : Person
  owner : Person
  qualification : Qualification
  permissions : Permissions
  revoked : Bool
  usesLeft : Nat

/-- Every condition must hold. The reader must be the owner. -/
def allowed (r : Request Person) : Bool :=
  decide (r.reader = r.owner) && qualified r.qualification && r.permissions.retrieve &&
    r.permissions.disclose && !r.revoked && decide (0 < r.usesLeft)

/-- Reading gives the owner's part and uses the permission once. -/
def read (x : Space Person) (r : Request Person) : Option (Carrier × Request Person) :=
  if allowed r = true then some (x r.owner, { r with usesLeft := r.usesLeft - 1 }) else none

theorem refused_when_not_allowed (x : Space Person) (r : Request Person)
    (h : allowed r = false) : read x r = none := by
  unfold read
  rw [if_neg]
  rw [h]
  exact Bool.false_ne_true

theorem nobody_else_can_read (x : Space Person) (r : Request Person)
    (h : r.reader ≠ r.owner) : read x r = none :=
  refused_when_not_allowed x r (by simp [allowed, h])

theorem no_read_without_retrieval_permission (x : Space Person) (r : Request Person)
    (h : r.permissions.retrieve = false) : read x r = none :=
  refused_when_not_allowed x r (by simp [allowed, h])

theorem no_read_without_disclosure_permission (x : Space Person) (r : Request Person)
    (h : r.permissions.disclose = false) : read x r = none :=
  refused_when_not_allowed x r (by simp [allowed, h])

theorem no_read_after_permission_is_revoked (x : Space Person) (r : Request Person)
    (h : r.revoked = true) : read x r = none :=
  refused_when_not_allowed x r (by simp [allowed, h])

theorem no_read_when_permission_is_used_up (x : Space Person) (r : Request Person)
    (h : r.usesLeft = 0) : read x r = none :=
  refused_when_not_allowed x r (by simp [allowed, h])

/-- The rules are not empty: a request that meets every condition is answered. -/
theorem allowed_read_is_answered (x : Space Person) (r : Request Person)
    (h : allowed r = true) :
    read x r = some (x r.owner, { r with usesLeft := r.usesLeft - 1 }) := by
  unfold read
  rw [if_pos h]

/-- Whatever is read is the reader's own part, exactly, under a full permission. -/
theorem read_gives_only_your_own_part (x : Space Person) (r after : Request Person) (v : Carrier)
    (h : read x r = some (v, after)) :
    allowed r = true ∧ r.reader = r.owner ∧ v = x r.reader := by
  by_cases ha : allowed r = true
  · have own : r.reader = r.owner := by
      by_cases ho : r.reader = r.owner
      · exact ho
      · simp [allowed, ho] at ha
    rw [allowed_read_is_answered x r ha] at h
    have hv := congrArg Prod.fst (Option.some.inj h)
    exact ⟨ha, own, by rw [own]; exact hv.symm⟩
  · unfold read at h
    rw [if_neg ha] at h
    cases h

/-- A one-time permission works once. -/
theorem one_time_permission_works_once (x y : Space Person) (r after : Request Person)
    (v : Carrier) (one : r.usesLeft = 1) (h : read x r = some (v, after)) :
    read y after = none := by
  have ha := (read_gives_only_your_own_part x r after v h).1
  rw [allowed_read_is_answered x r ha] at h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  apply no_read_when_permission_is_used_up
  show r.usesLeft - 1 = 0
  rw [one]

/-- What you read depends on your part alone. It reveals nothing about anyone else. -/
theorem read_reveals_nothing_about_others (x y : Space Person) (r : Request Person)
    (h : x r.owner = y r.owner) : read x r = read y r := by
  unfold read
  rw [h]

/-- Another person saving a memory never changes what you read. -/
theorem others_saving_does_not_change_your_read (m : Memory Person) (x : Space Person)
    (r : Request Person) (h : r.owner ≠ m.owner) : read (save m x) r = read x r :=
  read_reveals_nothing_about_others _ _ r (saving_changes_only_the_owner m r.owner h x)

/-- Another person forgetting never changes what you read. -/
theorem others_forgetting_does_not_change_your_read (p : Person) (x : Space Person)
    (r : Request Person) (h : r.owner ≠ p) : read (forget p x) r = read x r :=
  read_reveals_nothing_about_others _ _ r (forgetting_leaves_everyone_else p r.owner h x)

/-- Permission to read is not permission to put H_people in the packet the models share. -/
theorem reading_is_not_model_packet_admission (r : Request Person) (_ : allowed r = true)
    (field projection : Bool) (h : r.permissions.jcpAdmission = false) :
    jcpReady r.qualification r.permissions field projection = false :=
  jcp_authority_required r.qualification r.permissions field projection h

end

end ALLIS.HPeople
