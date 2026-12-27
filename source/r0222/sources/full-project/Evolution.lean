import Handoff

/-! Q7C: request-local candidate updates over a fixed admitted public relation.
The gate is an abstract evidence contract, not a proof of IO, trusted authority,
concurrency, cryptographic binding or real cognitive semantics. -/
namespace ALLIS.Q7C
open ALLIS.Q7B
open scoped BigOperators

def rowResponse {ι κ : Type} [Fintype κ] (g : κ → ℤ) (w : ι → κ → ℤ) : ι → ℤ :=
  fun i => ∑ j, w i j * g j

def responseScore {ι : Type} [Fintype ι] (s c : ι → ℤ) : ℤ :=
  ∑ i, s i * c i

theorem score_add {ι : Type} [Fintype ι] (s delta c : ι → ℤ) :
    responseScore (fun i => s i + delta i) c = responseScore s c + responseScore delta c := by
  simp only [responseScore, add_mul, Finset.sum_add_distrib]

structure Working (ι κ : Type) where
  binding : Binding
  revision : Nat
  s : ι → ℤ
  g : κ → ℤ
  w : ι → κ → ℤ
  response : ι → ℤ
  score : ℤ

def consistent {ι κ : Type} [Fintype ι] [Fintype κ] (st : Working ι κ) : Prop :=
  st.response = rowResponse st.g st.w ∧ st.score = responseScore st.s st.response

def initial {ι κ : Type} [Fintype ι] [Fintype κ] (b : Binding)
    (s : ι → ℤ) (g : κ → ℤ) (w : ι → κ → ℤ) : Working ι κ :=
  ⟨b, 0, s, g, w, rowResponse g w, responseScore s (rowResponse g w)⟩

def enter {ι κ : Type} [Fintype ι] [Fintype κ] (r : Request) (e : Evidence)
    (s : ι → ℤ) (g : κ → ℤ) (w : ι → κ → ℤ) : Option (Working ι κ) :=
  handoff r e (fun _ => initial r.binding s g w)

theorem initial_consistent {ι κ : Type} [Fintype ι] [Fintype κ] (b : Binding)
    (s : ι → ℤ) (g : κ → ℤ) (w : ι → κ → ℤ) : consistent (initial b s g w) :=
  ⟨rfl, rfl⟩

theorem enter_consistent {ι κ : Type} [Fintype ι] [Fintype κ] (r : Request) (e : Evidence)
    (s : ι → ℤ) (g : κ → ℤ) (w : ι → κ → ℤ) (v : Working ι κ)
    (h : enter r e s g w = some v) : gate r e = true ∧ consistent v := by
  obtain ⟨hg, hv⟩ := handoff_success r e (fun _ => initial r.binding s g w) v h
  subst v
  exact ⟨hg, initial_consistent r.binding s g w⟩

theorem consistent_exact {ι κ : Type} [Fintype ι] [Fintype κ] (st : Working ι κ)
    (h : consistent st) : st.score = jointScore st.s st.g st.w := by
  rw [h.2, h.1]
  exact (contracted_exact st.s st.g st.w).symm

-- Only the working hypothesis changes. The admitted source and its relation
-- remain immutable. A source/configuration change requires a new handoff.
def advance {ι κ : Type} [Fintype ι] (st : Working ι κ) (delta : ι → ℤ) : Working ι κ :=
  ⟨st.binding, st.revision + 1, (fun i => st.s i + delta i), st.g, st.w,
    st.response, st.score + responseScore delta st.response⟩

theorem advance_consistent {ι κ : Type} [Fintype ι] [Fintype κ] (st : Working ι κ)
    (delta : ι → ℤ) (h : consistent st) : consistent (advance st delta) := by
  constructor
  · exact h.1
  · change st.score + responseScore delta st.response = responseScore (fun i => st.s i + delta i) st.response
    rw [h.2, score_add]

def updateGate {ι κ : Type} (r : Request) (e : Evidence) (st : Working ι κ)
    (expected : Nat) (deltaAuthorized : Bool) : Bool :=
  gate r e && decide (r.binding = st.binding) && decide (expected = st.revision) && deltaAuthorized

def step {ι κ : Type} [Fintype ι] (r : Request) (e : Evidence) (st : Working ι κ)
    (expected : Nat) (delta : ι → ℤ) (deltaAuthorized : Bool) : Option (Working ι κ) :=
  if updateGate r e st expected deltaAuthorized then some (advance st delta) else none

theorem step_success {ι κ : Type} [Fintype ι] (r : Request) (e : Evidence)
    (st v : Working ι κ) (expected : Nat) (delta : ι → ℤ) (a : Bool)
    (h : step r e st expected delta a = some v) :
    updateGate r e st expected a = true ∧ v = advance st delta := by
  by_cases hg : updateGate r e st expected a = true
  · have hv : advance st delta = v := by simpa [step, hg] using h
    exact ⟨hg, hv.symm⟩
  · simp [step, hg] at h

theorem step_consistent {ι κ : Type} [Fintype ι] [Fintype κ] (r : Request) (e : Evidence)
    (st v : Working ι κ) (expected : Nat) (delta : ι → ℤ) (a : Bool)
    (hc : consistent st) (h : step r e st expected delta a = some v) : consistent v := by
  rw [(step_success r e st v expected delta a h).2]
  exact advance_consistent st delta hc

theorem step_retains_source {ι κ : Type} [Fintype ι] (r : Request) (e : Evidence)
    (st v : Working ι κ) (expected : Nat) (delta : ι → ℤ) (a : Bool)
    (h : step r e st expected delta a = some v) :
    v.binding = st.binding ∧ v.g = st.g ∧ v.w = st.w ∧ v.response = st.response ∧ v.revision = st.revision + 1 := by
  rw [(step_success r e st v expected delta a h).2]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem stale_denied {ι κ : Type} [Fintype ι] (r : Request) (e : Evidence)
    (st : Working ι κ) (expected : Nat) (delta : ι → ℤ) (a : Bool)
    (h : expected ≠ st.revision) : step r e st expected delta a = none := by
  simp [step, updateGate, h]

theorem wrong_scope_denied {ι κ : Type} [Fintype ι] (r : Request) (e : Evidence)
    (st : Working ι κ) (expected : Nat) (delta : ι → ℤ) (a : Bool)
    (h : r.binding ≠ st.binding) : step r e st expected delta a = none := by
  simp [step, updateGate, h]

theorem revoked_denied {ι κ : Type} [Fintype ι] (r : Request) (e : Evidence)
    (st : Working ι κ) (expected : Nat) (delta : ι → ℤ) (a : Bool)
    (h : e.notRevoked = false) : step r e st expected delta a = none := by
  simp [step, updateGate, gate, h]

theorem unauthorized_delta_denied {ι κ : Type} [Fintype ι] (r : Request) (e : Evidence)
    (st : Working ι κ) (expected : Nat) (delta : ι → ℤ) : step r e st expected delta false = none := by
  simp [step, updateGate]

end ALLIS.Q7C
