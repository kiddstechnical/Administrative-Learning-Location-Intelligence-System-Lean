import GaugeTransport

/-! Q7G: request-local exact representation selection. Cost estimates are
external; witnesses and authorization are conditional, not cryptographic. The
direct branch denotes the relation, not a verified sparse implementation. -/
namespace ALLIS.Q7G
open ALLIS.Q7B ALLIS.Q7C ALLIS.Q7D ALLIS.Q7E ALLIS.Q7F

inductive Rep (ι κ β : Type) where
  | direct (w : ι → κ → ℤ)
  | factors (u : ι → β → ℤ) (v : β → κ → ℤ)

def relation {ι κ β : Type} [Fintype β] : Rep ι κ β → ι → κ → ℤ
  | .direct w => w
  | .factors u v => expand u v

def readScore {ι κ β : Type} [Fintype ι] [Fintype κ] [Fintype β]
    (s : ι → ℤ) (g : κ → ℤ) : Rep ι κ β → ℤ
  | .direct w => jointScore s g w
  | .factors u v => bondScore s g u v

theorem read_exact {ι κ β : Type} [Fintype ι] [Fintype κ] [Fintype β]
    (s : ι → ℤ) (g : κ → ℤ) (p : Rep ι κ β) :
    readScore s g p = jointScore s g (relation p) := by
  cases p with
  | direct w => rfl
  | factors u v => exact bond_score_exact s g u v

def preferFactors (verified : Bool) (directCost factorCost : Nat) : Bool :=
  verified && decide (factorCost < directCost)

def choose {ι κ β : Type} (w : ι → κ → ℤ) (u : ι → β → ℤ) (v : β → κ → ℤ)
    (verified : Bool) (directCost factorCost : Nat) : Rep ι κ β :=
  if preferFactors verified directCost factorCost then .factors u v else .direct w

theorem unverified_direct {ι κ β : Type} (w : ι → κ → ℤ) (u : ι → β → ℤ)
    (v : β → κ → ℤ) (d f : Nat) : choose w u v false d f = .direct w := by
  simp [choose, preferFactors]

theorem estimate_fallback {ι κ β : Type} (w : ι → κ → ℤ) (u : ι → β → ℤ)
    (v : β → κ → ℤ) (a : Bool) (d f : Nat) (h : d ≤ f) :
    choose w u v a d f = .direct w := by
  simp [choose, preferFactors, Nat.not_lt.mpr h]

theorem choose_exact {ι κ β : Type} [Fintype β] (w : ι → κ → ℤ)
    (u : ι → β → ℤ) (v : β → κ → ℤ) (a : Bool) (d f : Nat)
    (h : a = true → expand u v = w) : relation (choose w u v a d f) = w := by
  by_cases hp : preferFactors a d f = true
  · have ha : a = true := by
      cases a with
      | false => simp [preferFactors] at hp
      | true => rfl
    simpa [choose, hp, relation] using h ha
  · simp [choose, hp, relation]

def evolveRep {ι κ β : Type} [DecidableEq ι] (p : Rep ι κ β) (dst src : ι) (k : ℤ) : Rep ι κ β :=
  match p with
  | .direct w => .direct (mix w dst src k)
  | .factors u v => .factors (mix u dst src k) v

theorem evolve_exact {ι κ β : Type} [DecidableEq ι] [Fintype β]
    (p : Rep ι κ β) (dst src : ι) (k : ℤ) :
    relation (evolveRep p dst src k) = mix (relation p) dst src k := by
  cases p with
  | direct w => rfl
  | factors u v => exact mix_expand u v dst src k

structure Adaptive (ι κ β : Type) where
  source : Working ι κ
  revision : Nat
  rep : Rep ι κ β

def startAdaptive {ι κ β : Type} (st : Working ι κ) (u : ι → β → ℤ) (v : β → κ → ℤ)
    (a : Bool) (d f : Nat) : Adaptive ι κ β :=
  ⟨st, st.revision, choose st.w u v a d f⟩

theorem start_relation {ι κ β : Type} [Fintype β] (st : Working ι κ)
    (u : ι → β → ℤ) (v : β → κ → ℤ) (a : Bool) (d f : Nat)
    (h : a = true → expand u v = st.w) : relation (startAdaptive st u v a d f).rep = st.w :=
  choose_exact st.w u v a d f h

def adaptiveGate {ι κ β : Type} [DecidableEq ι] (r : Request) (e : Evidence) (st : Adaptive ι κ β)
    (expected : Nat) (dst src : ι) (a : Bool) : Bool :=
  gate r e && decide (r.binding = st.source.binding) && decide (expected = st.revision) && decide (dst ≠ src) && a

def advanceAdaptive {ι κ β : Type} [DecidableEq ι] (st : Adaptive ι κ β) (dst src : ι) (k : ℤ) : Adaptive ι κ β :=
  ⟨st.source, st.revision + 1, evolveRep st.rep dst src k⟩

def adaptiveStep {ι κ β : Type} [DecidableEq ι] (r : Request) (e : Evidence) (st : Adaptive ι κ β)
    (expected : Nat) (dst src : ι) (k : ℤ) (a : Bool) : Option (Adaptive ι κ β) :=
  if adaptiveGate r e st expected dst src a then some (advanceAdaptive st dst src k) else none

theorem adaptive_success {ι κ β : Type} [DecidableEq ι] (r : Request) (e : Evidence)
    (st out : Adaptive ι κ β) (expected : Nat) (dst src : ι) (k : ℤ) (a : Bool)
    (h : adaptiveStep r e st expected dst src k a = some out) :
    adaptiveGate r e st expected dst src a = true ∧ out = advanceAdaptive st dst src k := by
  by_cases hg : adaptiveGate r e st expected dst src a = true
  · have hv : advanceAdaptive st dst src k = out := by simpa [adaptiveStep, hg] using h
    exact ⟨hg, hv.symm⟩
  · simp [adaptiveStep, hg] at h

theorem adaptive_transition {ι κ β : Type} [DecidableEq ι] [Fintype β] (r : Request) (e : Evidence)
    (st out : Adaptive ι κ β) (expected : Nat) (dst src : ι) (k : ℤ) (a : Bool)
    (h : adaptiveStep r e st expected dst src k a = some out) :
    relation out.rep = mix (relation st.rep) dst src k := by
  rw [(adaptive_success r e st out expected dst src k a h).2]
  exact evolve_exact st.rep dst src k

theorem adaptive_source {ι κ β : Type} [DecidableEq ι] (r : Request) (e : Evidence)
    (st out : Adaptive ι κ β) (expected : Nat) (dst src : ι) (k : ℤ) (a : Bool)
    (h : adaptiveStep r e st expected dst src k a = some out) :
    out.source = st.source ∧ out.revision = st.revision + 1 := by
  rw [(adaptive_success r e st out expected dst src k a h).2]
  exact ⟨rfl, rfl⟩

theorem adaptive_stale {ι κ β : Type} [DecidableEq ι] (r : Request) (e : Evidence)
    (st : Adaptive ι κ β) (expected : Nat) (dst src : ι) (k : ℤ) (a : Bool) (h : expected ≠ st.revision) :
    adaptiveStep r e st expected dst src k a = none := by simp [adaptiveStep, adaptiveGate, h]

theorem adaptive_revoked {ι κ β : Type} [DecidableEq ι] (r : Request) (e : Evidence)
    (st : Adaptive ι κ β) (expected : Nat) (dst src : ι) (k : ℤ) (a : Bool) (h : e.notRevoked = false) :
    adaptiveStep r e st expected dst src k a = none := by simp [adaptiveStep, adaptiveGate, gate, h]

theorem adaptive_unauthorized {ι κ β : Type} [DecidableEq ι] (r : Request) (e : Evidence)
    (st : Adaptive ι κ β) (expected : Nat) (dst src : ι) (k : ℤ) :
    adaptiveStep r e st expected dst src k false = none := by simp [adaptiveStep, adaptiveGate]

def reindexRep {ι κ ν β : Type} (p : ν ≃ κ) : Rep ι κ β → Rep ι ν β
  | .direct w => .direct (reindexW p w)
  | .factors u v => .factors u (reindexW p v)

theorem view_relation {ι κ ν β : Type} [Fintype β] (p : ν ≃ κ) (x : Rep ι κ β) :
    relation (reindexRep p x) = reindexW p (relation x) := by
  cases x with
  | direct w => rfl
  | factors u v => exact expand_reindex p u v

theorem view_score {ι κ ν β : Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype β]
    (p : ν ≃ κ) (x : Rep ι κ β) (s : ι → ℤ) (g : κ → ℤ) :
    readScore s (reindexG p g) (reindexRep p x) = readScore s g x := by
  rw [read_exact, read_exact, view_relation, joint_invariant]

theorem canonical_gauge_score {ι κ : Type} [Fintype ι] [Fintype κ]
    (s : ι → ℤ) (g : κ → ℤ) (u : ι → Fin 2 → ℤ) (v : Fin 2 → κ → ℤ) (k : ℤ) :
    readScore s g (Rep.factors (leftGauge u k) (rightGauge v k)) = readScore s g (Rep.factors u v) :=
  gauge_score s g u v k

-- A score read is a separate permission from a state transition.
def queryGate {ι κ β : Type} (r : Request) (e : Evidence) (st : Adaptive ι κ β)
    (expected : Nat) (authorized : Bool) : Bool :=
  gate r e && decide (r.binding = st.source.binding) && decide (expected = st.revision) && authorized

def query {ι κ β : Type} [Fintype ι] [Fintype κ] [Fintype β]
    (r : Request) (e : Evidence) (st : Adaptive ι κ β) (expected : Nat)
    (s : ι → ℤ) (g : κ → ℤ) (authorized : Bool) : Option ℤ :=
  if queryGate r e st expected authorized then some (readScore s g st.rep) else none

theorem query_exact {ι κ β : Type} [Fintype ι] [Fintype κ] [Fintype β]
    (r : Request) (e : Evidence) (st : Adaptive ι κ β) (expected : Nat)
    (s : ι → ℤ) (g : κ → ℤ) (a : Bool) (z : ℤ)
    (h : query r e st expected s g a = some z) :
    queryGate r e st expected a = true ∧ z = jointScore s g (relation st.rep) := by
  by_cases hg : queryGate r e st expected a = true
  · have hz : readScore s g st.rep = z := by simpa [query, hg] using h
    exact ⟨hg, hz.symm.trans (read_exact s g st.rep)⟩
  · simp [query, hg] at h

theorem query_unauthorized {ι κ β : Type} [Fintype ι] [Fintype κ] [Fintype β]
    (r : Request) (e : Evidence) (st : Adaptive ι κ β) (expected : Nat)
    (s : ι → ℤ) (g : κ → ℤ) : query r e st expected s g false = none := by
  simp [query, queryGate]

end ALLIS.Q7G
