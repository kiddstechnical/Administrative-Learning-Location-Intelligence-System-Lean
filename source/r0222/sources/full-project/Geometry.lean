import Evolution

/-! Q7D: finite geographic feature reindexing and independent lattice geometry.
A feature permutation is not a GIS CRS transformation. Evidence flags stand
for external exact-map and scope verification, not cryptographic proofs.
A derived view retains canonical source identity, never claims that its bytes
are the original payload. No JCP admission or production mutation. -/
namespace ALLIS.Q7D
open ALLIS.Q7B ALLIS.Q7C
open scoped BigOperators

def reindexG {κ ν : Type} (p : ν ≃ κ) (g : κ → ℤ) : ν → ℤ := fun j => g (p j)
def reindexW {ι κ ν : Type} (p : ν ≃ κ) (w : ι → κ → ℤ) : ι → ν → ℤ := fun i j => w i (p j)

theorem response_invariant {ι κ ν : Type} [Fintype κ] [Fintype ν]
    (p : ν ≃ κ) (g : κ → ℤ) (w : ι → κ → ℤ) :
    rowResponse (reindexG p g) (reindexW p w) = rowResponse g w := by
  funext i
  simpa only [rowResponse, reindexG, reindexW] using (Equiv.sum_comp p (fun j => w i j * g j))

theorem joint_invariant {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    (p : ν ≃ κ) (s : ι → ℤ) (g : κ → ℤ) (w : ι → κ → ℤ) :
    jointScore s (reindexG p g) (reindexW p w) = jointScore s g w := by
  rw [contracted_exact s (reindexG p g) (reindexW p w), contracted_exact s g w]
  change responseScore s (rowResponse (reindexG p g) (reindexW p w)) = responseScore s (rowResponse g w)
  rw [response_invariant]

theorem reindex_roundtrip {κ ν : Type} (p : ν ≃ κ) (g : κ → ℤ) :
    reindexG p.symm (reindexG p g) = g := by
  funext j
  simp [reindexG]

-- Independent geometric anchor control, on an exact integer lattice only.
def squaredDistance (a b : ℤ × ℤ) : ℤ := (a.1-b.1)^2 + (a.2-b.2)^2
def translate (t a : ℤ × ℤ) : ℤ × ℤ := (a.1+t.1, a.2+t.2)
def swapAxes (a : ℤ × ℤ) : ℤ × ℤ := (a.2, a.1)

theorem translation_invariant (t a b : ℤ × ℤ) :
    squaredDistance (translate t a) (translate t b) = squaredDistance a b := by
  simp only [squaredDistance, translate]
  ring

theorem swap_invariant (a b : ℤ × ℤ) :
    squaredDistance (swapAxes a) (swapAxes b) = squaredDistance a b := by
  simp only [squaredDistance, swapAxes]
  ring

structure MapEvidence where
  sourceBinding : Binding
  revision : Nat
  sourceFrame : String
  targetFrame : String
  mapRef : String
  exactMapVerified : Bool
  targetUseAuthorized : Bool

def transportGate {ι κ : Type} (r : Request) (e : Evidence) (st : Working ι κ)
    (m : MapEvidence) : Bool :=
  gate r e && decide (r.binding = st.binding) && decide (m.sourceBinding = st.binding) &&
  decide (m.revision = st.revision) && decide (m.sourceFrame ≠ "") &&
  decide (m.targetFrame ≠ "") && decide (m.mapRef ≠ "") &&
  m.exactMapVerified && m.targetUseAuthorized

structure GeoView (ι ν : Type) where
  sourceBinding : Binding
  revision : Nat
  sourceFrame : String
  targetFrame : String
  mapRef : String
  s : ι → ℤ
  g : ν → ℤ
  w : ι → ν → ℤ
  score : ℤ

def makeView {ι κ ν : Type} (st : Working ι κ) (m : MapEvidence) (p : ν ≃ κ) : GeoView ι ν :=
  ⟨st.binding, st.revision, m.sourceFrame, m.targetFrame, m.mapRef, st.s,
    reindexG p st.g, reindexW p st.w, st.score⟩

def transport {ι κ ν : Type} (r : Request) (e : Evidence) (st : Working ι κ)
    (m : MapEvidence) (p : ν ≃ κ) : Option (GeoView ι ν) :=
  if transportGate r e st m then some (makeView st m p) else none

theorem transport_success {ι κ ν : Type} (r : Request) (e : Evidence) (st : Working ι κ)
    (m : MapEvidence) (p : ν ≃ κ) (v : GeoView ι ν)
    (h : transport r e st m p = some v) : transportGate r e st m = true ∧ v = makeView st m p := by
  by_cases hg : transportGate r e st m = true
  · have hv : makeView st m p = v := by simpa [transport, hg] using h
    exact ⟨hg, hv.symm⟩
  · simp [transport, hg] at h

theorem view_exact {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    (r : Request) (e : Evidence) (st : Working ι κ) (m : MapEvidence) (p : ν ≃ κ)
    (v : GeoView ι ν) (hc : consistent st) (h : transport r e st m p = some v) :
    v.score = jointScore v.s v.g v.w := by
  rw [(transport_success r e st m p v h).2]
  change st.score = jointScore st.s (reindexG p st.g) (reindexW p st.w)
  rw [joint_invariant]
  exact consistent_exact st hc

theorem view_retains_identity {ι κ ν : Type} (r : Request) (e : Evidence) (st : Working ι κ)
    (m : MapEvidence) (p : ν ≃ κ) (v : GeoView ι ν)
    (h : transport r e st m p = some v) :
    v.sourceBinding = st.binding ∧ v.revision = st.revision ∧ v.targetFrame = m.targetFrame := by
  rw [(transport_success r e st m p v h).2]
  exact ⟨rfl, rfl, rfl⟩

theorem stale_map_denied {ι κ ν : Type} (r : Request) (e : Evidence) (st : Working ι κ)
    (m : MapEvidence) (p : ν ≃ κ) (h : m.revision ≠ st.revision) : transport r e st m p = none := by
  simp [transport, transportGate, h]

theorem wrong_source_denied {ι κ ν : Type} (r : Request) (e : Evidence) (st : Working ι κ)
    (m : MapEvidence) (p : ν ≃ κ) (h : m.sourceBinding ≠ st.binding) : transport r e st m p = none := by
  simp [transport, transportGate, h]

theorem unverified_map_denied {ι κ ν : Type} (r : Request) (e : Evidence) (st : Working ι κ)
    (m : MapEvidence) (p : ν ≃ κ) (h : m.exactMapVerified = false) : transport r e st m p = none := by
  simp [transport, transportGate, h]

theorem target_denied {ι κ ν : Type} (r : Request) (e : Evidence) (st : Working ι κ)
    (m : MapEvidence) (p : ν ≃ κ) (h : m.targetUseAuthorized = false) : transport r e st m p = none := by
  simp [transport, transportGate, h]

theorem revoked_transport_denied {ι κ ν : Type} (r : Request) (e : Evidence) (st : Working ι κ)
    (m : MapEvidence) (p : ν ≃ κ) (h : e.notRevoked = false) : transport r e st m p = none := by
  simp [transport, transportGate, gate, h]
end ALLIS.Q7D
