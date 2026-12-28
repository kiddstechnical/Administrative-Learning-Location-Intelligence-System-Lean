/-
ALLIS memory path, release R0227.

A step-by-step model of `memory_approver.py`, `memory_keeper.py`,
`memory_lane_client.py`, `application/hpeople_packet_lane.py`, and the final
check in `ms_jarvis_unified_gateway.py`. People, sessions, keys, texts, and
references are numbers. Where the program checks first and acts a moment later,
the model has two separate steps, so other people and other actions can fall
between them.
-/
namespace ALLIS.MemoryPath

structure Record where
  owner : Nat
  ref : Nat
  text : Nat
  keep : Bool
  expires : Option Nat
  savedAt : Nat
deriving DecidableEq, Repr

/-- What the browser signs: one permission, one question, one person, exact references. -/
structure Payload where
  perm : Nat
  req : Nat
  person : Nat
  question : Nat
  refs : List Nat
deriving DecidableEq, Repr

/-- A signature that verifies: made with `key` over exactly `payload`. -/
structure Sig where
  key : Nat
  payload : Payload
deriving DecidableEq, Repr

inductive OState | waiting | released | declined
deriving DecidableEq, Repr

structure Offer where
  payload : Payload
  session : Nat
  rows : List Record
  ends : Nat
  state : OState
  checked : Option Sig
  handed : Bool
deriving DecidableEq, Repr

structure Entry where
  payload : Payload
  sig : Sig
deriving DecidableEq, Repr

/-- Records given to the gateway for the packet the models see, or delivered inside an answer. -/
structure Use where
  payload : Payload
  rows : List Record
deriving DecidableEq, Repr

structure Pending where
  person : Nat
  ref : Nat
  text : Nat
deriving DecidableEq, Repr

structure World where
  now : Nat := 0
  store : List Record := []
  off : List Nat := []
  ownerOff : Bool := false
  sessions : List (Nat × Nat) := []
  keys : List (Nat × Nat) := []
  offers : List Offer := []
  log : List Entry := []
  handed : List Use := []
  delivered : List Use := []
  pending : List Pending := []
  /-- history only: every key a signed-in person ever enrolled -/
  everKeys : List (Nat × Nat) := []
  /-- history only: every text a signed-in person sent or wrote -/
  typed : List (Nat × Nat) := []
deriving DecidableEq, Repr

def World.who (w : World) (t : Nat) : Option Nat := (w.sessions.find? (fun x => x.1 == t)).map (·.2)

def World.allowed (w : World) (t p : Nat) : Bool :=
  !w.ownerOff && w.who t == some p && !w.off.contains p

def live (now : Nat) (r : Record) : Bool := match r.expires with | none => true | some e => decide (now < e)

def World.usable (w : World) (p : Nat) (rows : List Record) : List Record :=
  (rows.filter (fun r => r.owner == p && r.keep && live w.now r)).take 8

def World.fetch (w : World) (p : Nat) (refs : List Nat) : List Record :=
  refs.filterMap (fun x => w.store.find? (fun r => r.owner == p && r.ref == x))

def World.has (w : World) (p x : Nat) : Bool := w.store.any (fun r => r.owner == p && r.ref == x)

def World.add (w : World) (p x text : Nat) : List Record :=
  if w.has p x then w.store else w.store ++ [⟨p, x, text, true, none, w.now⟩]

def change (offers : List Offer) (perm : Nat) (f : Offer → Offer) : List Offer :=
  offers.map (fun o => if o.payload.perm == perm then f o else o)

def World.offer? (w : World) (perm : Nat) : Option Offer := w.offers.find? (fun o => o.payload.perm == perm)

inductive Action
  | tick (n : Nat)
  | ownerSwitch (off : Bool)
  | signIn (t p : Nat)
  | signOut (t : Nat)
  | addKey (t k : Nat)
  | dropKey (t k : Nat)
  | switchOn (t : Nat)
  /-- the person's "off" is written down -/
  | switchOff (t : Nat)
  /-- every question of theirs still waiting for a signature goes on without memory -/
  | switchSettle (p : Nat)
  /-- a memory the person writes on their account page -/
  | write (t ref text : Nat)
  /-- a prompt passes the checks for being kept -/
  | keepCheck (t p ref text : Nat)
  /-- a moment later it is written to the store -/
  | keepWrite (i : Nat)
  | delete (t ref : Nat)
  | deleteAll (t : Nat)
  /-- `found` is whatever the search returned; `sawOn` is the switch as seen a moment earlier -/
  | offer (t p perm req question : Nat) (found : List Record) (sawOn : Bool)
  | submitCheck (t perm : Nat) (sig : Sig)
  | submitCommit (perm : Nat)
  | decline (t perm : Nat)
  | giveUp (perm : Nat)
  /-- the released records go to the gateway, for the packet the models see -/
  | handOver (perm : Nat)
  /-- the last check, before an answer that used memory goes out -/
  | finish (t p req : Nat)
  | close (req : Nat)
  /-- ALLIS stops and starts again: open questions and prompts on their way in are lost, the approval log stays -/
  | restart

/-- `none` means refused, with nothing changed. -/
def step (w : World) : Action → Option World
  | .tick n => some { w with now := w.now + n }
  | .ownerSwitch b => some { w with ownerOff := b }
  | .signIn t p => if (w.who t).isNone then some { w with sessions := (t, p) :: w.sessions } else none
  | .signOut t => some { w with sessions := w.sessions.filter (fun x => x.1 != t) }
  | .addKey t k => match w.who t with
    | some p => some { w with keys := (p, k) :: w.keys, everKeys := (p, k) :: w.everKeys }
    | none => none
  | .dropKey t k => match w.who t with
    | some p => some { w with keys := w.keys.filter (fun x => x != (p, k)) }
    | none => none
  | .switchOn t => match w.who t with
    | some p => some { w with off := w.off.filter (fun x => x != p) }
    | none => none
  | .switchOff t => match w.who t with
    | some p => some { w with off := p :: w.off }
    | none => none
  | .switchSettle p => some { w with offers := w.offers.map (fun o =>
      if o.payload.person == p && o.state == .waiting then { o with state := .declined } else o) }
  | .write t x text => match w.who t with
    | some p => some { w with store := w.add p x text, typed := (p, text) :: w.typed }
    | none => none
  | .keepCheck t p x text =>
    if w.allowed t p then some { w with pending := w.pending ++ [⟨p, x, text⟩], typed := (p, text) :: w.typed } else none
  | .keepWrite i => match w.pending[i]? with
    | some k => some { w with store := w.add k.person k.ref k.text, pending := w.pending.eraseIdx i }
    | none => none
  | .delete t x => match w.who t with
    | some p => some { w with store := w.store.filter (fun r => !(r.owner == p && r.ref == x)) }
    | none => none
  | .deleteAll t => match w.who t with
    | some p => some { w with store := w.store.filter (fun r => !(r.owner == p)) }
    | none => none
  | .offer t p perm req question found sawOn =>
    let rows := w.usable p (found.filter (fun r => r.text != question))
    if sawOn && !rows.isEmpty && w.offers.all (fun o => o.payload.perm != perm && o.payload.req != req)
        && w.log.all (fun e => e.payload.perm != perm) then
      some { w with offers := w.offers ++ [⟨⟨perm, req, p, question, rows.map (·.ref)⟩, t, rows, w.now + 300, .waiting, none, false⟩] }
    else none
  | .submitCheck t perm sig => match w.offer? perm with
    | some o =>
      if o.session == t && w.allowed t o.payload.person && sig.payload == o.payload
          && w.keys.contains (o.payload.person, sig.key)
          && w.usable o.payload.person (w.fetch o.payload.person (o.rows.map (·.ref))) == o.rows then
        some { w with offers := change w.offers perm (fun o => { o with checked := some sig }) }
      else none
    | none => none
  | .submitCommit perm => match w.offer? perm with
    | some o => match o.checked with
      | some sig =>
        if o.state == .waiting && decide (w.now < o.ends)
            && w.log.all (fun e => e.payload.perm != o.payload.perm && e.payload.req != o.payload.req) then
          some { w with offers := change w.offers perm (fun o => { o with state := .released }), log := ⟨o.payload, sig⟩ :: w.log }
        else none
      | none => none
    | none => none
  | .decline t perm => match w.offer? perm with
    | some o => if o.session == t && w.who t == some o.payload.person && o.state == .waiting then
        some { w with offers := change w.offers perm (fun o => { o with state := .declined }) } else none
    | none => none
  | .giveUp perm => match w.offer? perm with
    | some o => if o.state != .released then some { w with offers := w.offers.filter (fun o => o.payload.perm != perm) } else none
    | none => none
  | .handOver perm => match w.offer? perm with
    | some o => if o.state == .released && !o.handed then
        some { w with offers := change w.offers perm (fun o => { o with handed := true }), handed := ⟨o.payload, o.rows⟩ :: w.handed } else none
    | none => none
  | .finish t p req => match w.offers.find? (fun o => o.payload.req == req) with
    | some o =>
      if o.state == .released && o.handed && o.payload.person == p && o.session == t && w.allowed t p
          && (match o.checked with | some sig => w.keys.contains (p, sig.key) | none => false)
          && w.usable p (w.fetch p (o.rows.map (·.ref))) == o.rows then
        some { w with delivered := ⟨o.payload, o.rows⟩ :: w.delivered, offers := w.offers.filter (fun o => o.payload.req != req) }
      else none
    | none => none
  | .close req => some { w with offers := w.offers.filter (fun o => o.payload.req != req) }
  | .restart => some { w with offers := [], pending := [] }

/-- `w` can become `v` by allowed steps, every one of which meets `ok`. -/
inductive Path (ok : World → Action → Prop) (w : World) : World → Prop
  | refl : Path ok w w
  | next {v u a} : Path ok w v → ok v a → step v a = some u → Path ok w u

/-- A fresh start: nothing offered, approved, handed over or waiting. What is already saved stays. -/
structure Fresh (w : World) : Prop where
  offers : w.offers = []
  log : w.log = []
  handed : w.handed = []
  delivered : w.delivered = []
  pending : w.pending = []
  keys : w.everKeys = w.keys
  typed : w.typed = []

abbrev Any : World → Action → Prop := fun _ _ => True

/-! ### Small facts -/

theorem who_mem {w : World} {t p : Nat} (h : w.allowed t p = true) : w.who t = some p := by
  simp [World.allowed] at h; exact h.1.2

theorem allowed_on {w : World} {t p : Nat} (h : w.allowed t p = true) : p ∉ w.off := by
  simp [World.allowed] at h; exact h.2

theorem usable_own {w : World} {p : Nat} {rows : List Record} : ∀ r ∈ w.usable p rows, r.owner = p := by
  intro r h
  have := List.mem_of_mem_take h
  simp [List.mem_filter] at this
  exact this.2.1.1

theorem usable_sub {w : World} {p : Nat} {rows : List Record} : ∀ r ∈ w.usable p rows, r ∈ rows := by
  intro r h
  exact (List.mem_filter.mp (List.mem_of_mem_take h)).1

theorem fetch_mem {w : World} {p : Nat} {refs : List Nat} : ∀ r ∈ w.fetch p refs, r ∈ w.store := by
  intro r h
  simp only [World.fetch, List.mem_filterMap] at h
  obtain ⟨x, _, hx⟩ := h
  exact List.mem_of_find?_eq_some hx

theorem offer_mem {w : World} {perm : Nat} {o : Offer} (h : w.offer? perm = some o) :
    o ∈ w.offers ∧ o.payload.perm = perm := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simpa using this

theorem mem_change {l : List Offer} {perm : Nat} {f : Offer → Offer} {o : Offer} (h : o ∈ change l perm f) :
    (o ∈ l ∧ o.payload.perm ≠ perm) ∨ ∃ o' ∈ l, o'.payload.perm = perm ∧ o = f o' := by
  simp only [change, List.mem_map] at h
  obtain ⟨o', ho', e⟩ := h
  by_cases c : o'.payload.perm = perm
  · right; exact ⟨o', ho', c, by simpa [c] using e.symm⟩
  · left; have : o' = o := by simpa [c] using e
    subst this; exact ⟨ho', c⟩

theorem change_perms {l : List Offer} {perm : Nat} {f : Offer → Offer} (hf : ∀ o, (f o).payload = o.payload) :
    (change l perm f).map (·.payload.perm) = l.map (·.payload.perm) := by
  simp only [change, List.map_map]
  apply List.map_congr_left
  intro o _
  simp only [Function.comp]
  split <;> simp [hf]

theorem same_offer {l : List Offer} (nd : (l.map (·.payload.perm)).Nodup) {a b : Offer} (ha : a ∈ l) (hb : b ∈ l)
    (e : a.payload.perm = b.payload.perm) : a = b := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at nd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd e.symm (nd.1 b hb')
    · exact absurd e (nd.1 a ha')
    · exact ih nd.2 ha' hb'

/-! ### What is true in every state ALLIS can reach -/

structure Good (w : World) : Prop where
  keysEver : ∀ x ∈ w.keys, x ∈ w.everKeys
  own : ∀ o ∈ w.offers, ∀ r ∈ o.rows, r.owner = o.payload.person
  refs : ∀ o ∈ w.offers, o.payload.refs = o.rows.map (·.ref)
  chk : ∀ o ∈ w.offers, ∀ s, o.checked = some s → s.payload = o.payload ∧ (o.payload.person, s.key) ∈ w.everKeys
  rel : ∀ o ∈ w.offers, o.state = .released → ∃ e ∈ w.log, e.payload = o.payload
  perms : (w.offers.map (·.payload.perm)).Nodup
  logSig : ∀ e ∈ w.log, e.sig.payload = e.payload ∧ (e.payload.person, e.sig.key) ∈ w.everKeys
  logPerm : (w.log.map (·.payload.perm)).Nodup
  logReq : (w.log.map (·.payload.req)).Nodup
  handOwn : ∀ h ∈ w.handed, (∀ r ∈ h.rows, r.owner = h.payload.person) ∧ h.payload.refs = h.rows.map (·.ref) ∧ ∃ e ∈ w.log, e.payload = h.payload
  handPerm : (w.handed.map (·.payload.perm)).Nodup
  notYet : ∀ o ∈ w.offers, o.handed = false → ∀ h ∈ w.handed, h.payload.perm ≠ o.payload.perm
  yet : ∀ o ∈ w.offers, o.handed = true → ⟨o.payload, o.rows⟩ ∈ w.handed
  deliv : ∀ d ∈ w.delivered, d ∈ w.handed

theorem good_fresh {w : World} (f : Fresh w) : Good w := by
  constructor <;> simp [f.offers, f.log, f.handed, f.delivered, f.keys]

/-- Taking offers away, or changing nothing about offers, approvals, and records in use, keeps everything true. -/
theorem good_less {w v : World} (g : Good w) (ho : ∀ o ∈ v.offers, o ∈ w.offers)
    (np : (v.offers.map (·.payload.perm)).Nodup) (hl : v.log = w.log) (hh : v.handed = w.handed)
    (hd : ∀ d ∈ v.delivered, d ∈ w.handed) (hk : ∀ x ∈ v.keys, x ∈ v.everKeys) (he : ∀ x ∈ w.everKeys, x ∈ v.everKeys) : Good v := by
  refine ⟨hk, fun o h => g.own o (ho o h), fun o h => g.refs o (ho o h), ?_, ?_, np, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro o h s hs; exact ⟨(g.chk o (ho o h) s hs).1, he _ (g.chk o (ho o h) s hs).2⟩
  · intro o h r; rw [hl]; exact g.rel o (ho o h) r
  · intro e h; rw [hl] at h; exact ⟨(g.logSig e h).1, he _ (g.logSig e h).2⟩
  · rw [hl]; exact g.logPerm
  · rw [hl]; exact g.logReq
  · rw [hh, hl]; exact g.handOwn
  · rw [hh]; exact g.handPerm
  · rw [hh]; intro o h; exact g.notYet o (ho o h)
  · rw [hh]; intro o h; exact g.yet o (ho o h)
  · rw [hh]; exact hd

theorem nodup_filter {l : List Offer} {q : Offer → Bool} (nd : (l.map (·.payload.perm)).Nodup) :
    ((l.filter q).map (·.payload.perm)).Nodup :=
  nd.sublist ((List.filter_sublist).map _)

/-- Changing only the state (away from released) or the check of offers. -/
theorem good_state {w : World} (g : Good w) {f : Offer → Offer} {l : List Offer}
    (hp : l.map (·.payload.perm) = w.offers.map (·.payload.perm))
    (hm : ∀ o ∈ l, o ∈ w.offers ∨ ∃ o' ∈ w.offers, o = f o')
    (h1 : ∀ o ∈ w.offers, (f o).payload = o.payload ∧ (f o).rows = o.rows ∧ (f o).handed = o.handed)
    (h2 : ∀ o ∈ w.offers, f o ∈ l → (f o).state = .released → o.state = .released)
    (h3 : ∀ o ∈ w.offers, f o ∈ l → ∀ s, (f o).checked = some s → s.payload = o.payload ∧ (o.payload.person, s.key) ∈ w.everKeys) :
    Good { w with offers := l } := by
  refine ⟨g.keysEver, ?_, ?_, ?_, ?_, by rw [hp]; exact g.perms, g.logSig, g.logPerm, g.logReq, g.handOwn, g.handPerm, ?_, ?_, g.deliv⟩
  all_goals
    intro o h
    rcases hm o h with h' | ⟨o', h', rfl⟩
  · exact g.own o h'
  · rw [(h1 o' h').1, (h1 o' h').2.1]; exact g.own o' h'
  · exact g.refs o h'
  · rw [(h1 o' h').1, (h1 o' h').2.1]; exact g.refs o' h'
  · exact g.chk o h'
  · rw [(h1 o' h').1]; exact h3 o' h' h
  · exact g.rel o h'
  · rw [(h1 o' h').1]; intro r; exact g.rel o' h' (h2 o' h' h r)
  · exact g.notYet o h'
  · rw [(h1 o' h').1, (h1 o' h').2.2]; exact g.notYet o' h'
  · exact g.yet o h'
  · rw [(h1 o' h').1, (h1 o' h').2.1, (h1 o' h').2.2]; exact g.yet o' h'

theorem good_step {w v : World} {a : Action} (g : Good w) (s : step w a = some v) : Good v := by
  have base : ∀ v : World, v.offers = w.offers → v.log = w.log → v.handed = w.handed → v.delivered = w.delivered →
      (∀ x ∈ v.keys, x ∈ v.everKeys) → (∀ x ∈ w.everKeys, x ∈ v.everKeys) → Good v := by
    intro v e1 e2 e3 e4 h5 h6
    exact good_less g (by rw [e1]; exact fun _ h => h) (by rw [e1]; exact g.perms) e2 e3 (by rw [e4]; exact g.deliv) h5 h6
  cases a with
  | tick n => simp only [step, Option.some.injEq] at s; subst s; exact base _ rfl rfl rfl rfl g.keysEver (fun _ h => h)
  | ownerSwitch b => simp only [step, Option.some.injEq] at s; subst s; exact base _ rfl rfl rfl rfl g.keysEver (fun _ h => h)
  | signIn t p =>
    simp only [step] at s; split at s
    · simp only [Option.some.injEq] at s; subst s; exact base _ rfl rfl rfl rfl g.keysEver (fun _ h => h)
    · cases s
  | signOut t => simp only [step, Option.some.injEq] at s; subst s; exact base _ rfl rfl rfl rfl g.keysEver (fun _ h => h)
  | addKey t k =>
    simp only [step] at s; split at s
    · simp only [Option.some.injEq] at s; subst s
      refine base _ rfl rfl rfl rfl ?_ (fun _ h => List.mem_cons_of_mem _ h)
      intro x h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (g.keysEver x h)
    · cases s
  | dropKey t k =>
    simp only [step] at s; split at s
    · simp only [Option.some.injEq] at s; subst s
      exact base _ rfl rfl rfl rfl (fun x h => g.keysEver x (List.mem_filter.mp h).1) (fun _ h => h)
    · cases s
  | switchOn t | switchOff t | delete t x | deleteAll t | write t x text =>
    simp only [step] at s; split at s
    · simp only [Option.some.injEq] at s; subst s; exact base _ rfl rfl rfl rfl g.keysEver (fun _ h => h)
    · cases s
  | keepCheck t p x text =>
    simp only [step] at s; split at s
    · simp only [Option.some.injEq] at s; subst s; exact base _ rfl rfl rfl rfl g.keysEver (fun _ h => h)
    · cases s
  | keepWrite i =>
    simp only [step] at s; split at s
    · simp only [Option.some.injEq] at s; subst s; exact base _ rfl rfl rfl rfl g.keysEver (fun _ h => h)
    · cases s
  | switchSettle p =>
    simp only [step, Option.some.injEq] at s; subst s
    refine good_state g (f := fun o => { o with state := .declined }) ?_ ?_ (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ _ h => by cases h) (fun o h _ => g.chk o h)
    · simp only [List.map_map]; apply List.map_congr_left; intro o _; simp only [Function.comp]; split <;> rfl
    · intro o h
      simp only [List.mem_map] at h
      obtain ⟨o', h', e⟩ := h
      split at e
      · exact Or.inr ⟨o', h', e.symm⟩
      · exact Or.inl (e ▸ h')
  | offer t p perm req question found sawOn =>
    simp only [step] at s
    split at s
    case isFalse => cases s
    case isTrue c =>
      simp only [Option.some.injEq] at s; subst s
      simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at c
      obtain ⟨⟨_, c1⟩, c2⟩ := c
      refine ⟨g.keysEver, ?_, ?_, ?_, ?_, ?_, g.logSig, g.logPerm, g.logReq, g.handOwn, g.handPerm, ?_, ?_, g.deliv⟩
      · intro o h; rcases List.mem_append.mp h with h | h
        · exact g.own o h
        · rw [List.mem_singleton.mp h]; exact usable_own
      · intro o h; rcases List.mem_append.mp h with h | h
        · exact g.refs o h
        · rw [List.mem_singleton.mp h]
      · intro o h; rcases List.mem_append.mp h with h | h
        · exact g.chk o h
        · rw [List.mem_singleton.mp h]; intro _ e; cases e
      · intro o h; rcases List.mem_append.mp h with h | h
        · exact g.rel o h
        · rw [List.mem_singleton.mp h]; intro e; cases e
      · simp only [List.map_append, List.map_cons, List.map_nil]
        refine List.nodup_append.mpr ⟨g.perms, by simp, ?_⟩
        intro a ha b hb
        rw [List.mem_singleton.mp hb]
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ha
        exact (c1 o ho).1
      · intro o h; rcases List.mem_append.mp h with h | h
        · exact g.notYet o h
        · rw [List.mem_singleton.mp h]; intro _ u hu e
          obtain ⟨x, hx, ex⟩ := (g.handOwn u hu).2.2
          exact c2 x hx (by rw [ex]; exact e)
      · intro o h; rcases List.mem_append.mp h with h | h
        · exact g.yet o h
        · rw [List.mem_singleton.mp h]; intro e; cases e
  | submitCheck t perm sig =>
    simp only [step] at s
    split at s
    case h_2 => cases s
    case h_1 o ho =>
      split at s
      case isFalse => cases s
      case isTrue c =>
        simp only [Option.some.injEq] at s; subst s
        simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at c
        obtain ⟨⟨⟨_, c3⟩, c4⟩, _⟩ := c
        obtain ⟨mo, po⟩ := offer_mem ho
        refine good_state g (f := fun o => if o.payload.perm = perm then { o with checked := some sig } else o) (change_perms (fun _ => rfl)) ?_ ?_ ?_ ?_
        · intro x h
          rcases mem_change h with h | ⟨x', h', e, rfl⟩
          · exact Or.inl h.1
          · exact Or.inr ⟨x', h', by simp [e]⟩
        · intro x _; split <;> exact ⟨rfl, rfl, rfl⟩
        · intro x _ _; split <;> exact fun h => h
        · intro x hx _ s'
          split
          · rename_i e
            have : x = o := same_offer g.perms hx mo (e.trans po.symm)
            subst this
            intro q; cases q
            exact ⟨c3, g.keysEver _ c4⟩
          · exact g.chk x hx s'
  | submitCommit perm =>
    simp only [step] at s
    split at s
    case h_2 => cases s
    case h_1 o ho =>
      split at s
      case h_2 => cases s
      case h_1 sig hs =>
        split at s
        case isFalse => cases s
        case isTrue c =>
          simp only [Option.some.injEq] at s; subst s
          simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at c
          obtain ⟨_, c1⟩ := c
          obtain ⟨mo, po⟩ := offer_mem ho
          have key : ∀ x ∈ change w.offers perm (fun o => { o with state := .released }),
              ∃ y ∈ w.offers, x.payload = y.payload ∧ x.rows = y.rows ∧ x.handed = y.handed ∧ x.checked = y.checked ∧ (x.state = y.state ∨ y = o) := by
            intro x h
            rcases mem_change h with h | ⟨y, hy, e, rfl⟩
            · exact ⟨x, h.1, rfl, rfl, rfl, rfl, Or.inl rfl⟩
            · exact ⟨y, hy, rfl, rfl, rfl, rfl, Or.inr (same_offer g.perms hy mo (e.trans po.symm))⟩
          refine ⟨g.keysEver, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, g.handPerm, ?_, ?_, g.deliv⟩
          · intro x h; obtain ⟨y, hy, e1, e2, _⟩ := key x h; rw [e1, e2]; exact g.own y hy
          · intro x h; obtain ⟨y, hy, e1, e2, _⟩ := key x h; rw [e1, e2]; exact g.refs y hy
          · intro x h; obtain ⟨y, hy, e1, _, _, e4, _⟩ := key x h; rw [e1, e4]; exact g.chk y hy
          · intro x h r
            obtain ⟨y, hy, e1, _, _, _, e5⟩ := key x h
            rcases e5 with e5 | rfl
            · obtain ⟨e, he, ee⟩ := g.rel y hy (e5 ▸ r)
              exact ⟨e, List.mem_cons_of_mem _ he, by rw [ee, e1]⟩
            · exact ⟨_, List.mem_cons_self, e1.symm⟩
          · exact (change_perms (l := w.offers) (perm := perm) (f := fun o => { o with state := .released }) (fun _ => rfl)).symm ▸ g.perms
          · intro e h
            rcases List.mem_cons.mp h with rfl | h
            · exact g.chk o mo sig hs
            · exact g.logSig e h
          · simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
            exact ⟨fun e he => (c1 e he).1, g.logPerm⟩
          · simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
            exact ⟨fun e he => (c1 e he).2, g.logReq⟩
          · intro u h; obtain ⟨p1, p2, e, he, ee⟩ := g.handOwn u h
            exact ⟨p1, p2, e, List.mem_cons_of_mem _ he, ee⟩
          · intro x h; obtain ⟨y, hy, e1, _, e3, _⟩ := key x h; rw [e1, e3]; exact g.notYet y hy
          · intro x h; obtain ⟨y, hy, e1, e2, e3, _⟩ := key x h; rw [e1, e2, e3]; exact g.yet y hy
  | decline t perm =>
    simp only [step] at s
    split at s
    case h_2 => cases s
    case h_1 o ho =>
      split at s
      case isFalse => cases s
      case isTrue c =>
        simp only [Option.some.injEq] at s; subst s
        refine good_state g (f := fun o => { o with state := .declined }) (change_perms (fun _ => rfl)) ?_ (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ _ h => by cases h) (fun o h _ => g.chk o h)
        intro x h
        rcases mem_change h with h | ⟨x', h', _, rfl⟩
        · exact Or.inl h.1
        · exact Or.inr ⟨x', h', rfl⟩
  | giveUp perm =>
    simp only [step] at s
    split at s
    case h_2 => cases s
    case h_1 o ho =>
      split at s
      case isFalse => cases s
      case isTrue c =>
        simp only [Option.some.injEq] at s; subst s
        exact good_less g (fun x h => (List.mem_filter.mp h).1) (nodup_filter g.perms) rfl rfl g.deliv g.keysEver (fun _ h => h)
  | handOver perm =>
    simp only [step] at s
    split at s
    case h_2 => cases s
    case h_1 o ho =>
      split at s
      case isFalse => cases s
      case isTrue c =>
        simp only [Option.some.injEq] at s; subst s
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at c
        obtain ⟨mo, po⟩ := offer_mem ho
        have key : ∀ x ∈ change w.offers perm (fun o => { o with handed := true }),
            (x ∈ w.offers ∧ x.payload.perm ≠ perm) ∨ x = { o with handed := true } := by
          intro x h
          rcases mem_change h with h | ⟨y, hy, e, rfl⟩
          · exact Or.inl h
          · right; rw [same_offer g.perms hy mo (e.trans po.symm)]
        refine ⟨g.keysEver, ?_, ?_, ?_, ?_, ?_, g.logSig, g.logPerm, g.logReq, ?_, ?_, ?_, ?_, ?_⟩
        · intro x h; rcases key x h with h | rfl
          · exact g.own x h.1
          · exact g.own o mo
        · intro x h; rcases key x h with h | rfl
          · exact g.refs x h.1
          · exact g.refs o mo
        · intro x h; rcases key x h with h | rfl
          · exact g.chk x h.1
          · exact g.chk o mo
        · intro x h; rcases key x h with h | rfl
          · exact g.rel x h.1
          · exact g.rel o mo
        · exact (change_perms (l := w.offers) (perm := perm) (f := fun o => { o with handed := true }) (fun _ => rfl)).symm ▸ g.perms
        · intro u h; rcases List.mem_cons.mp h with rfl | h
          · exact ⟨g.own o mo, g.refs o mo, g.rel o mo c.1⟩
          · exact g.handOwn u h
        · simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
          exact ⟨fun u hu => g.notYet o mo c.2 u hu, g.handPerm⟩
        · intro x h n u hu
          rcases key x h with h | rfl
          · rcases List.mem_cons.mp hu with rfl | hu
            · exact fun e => h.2 (e.symm.trans po)
            · exact g.notYet x h.1 n u hu
          · cases n
        · intro x h n
          rcases key x h with h | rfl
          · exact List.mem_cons_of_mem _ (g.yet x h.1 n)
          · exact List.mem_cons_self
        · exact fun d hd => List.mem_cons_of_mem _ (g.deliv d hd)
  | finish t p req =>
    simp only [step] at s
    split at s
    case h_2 => cases s
    case h_1 o ho =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at s
      obtain ⟨c, rfl⟩ := s
      simp only [Bool.and_eq_true] at c
      refine good_less g (fun x h => (List.mem_filter.mp h).1) (nodup_filter g.perms) rfl rfl ?_ g.keysEver (fun _ h => h)
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact g.yet o (List.mem_of_find?_eq_some ho) c.1.1.1.1.1.2
      · exact g.deliv d hd
  | close req =>
    simp only [step, Option.some.injEq] at s; subst s
    exact good_less g (fun x h => (List.mem_filter.mp h).1) (nodup_filter g.perms) rfl rfl g.deliv g.keysEver (fun _ h => h)
  | restart =>
    simp only [step, Option.some.injEq] at s; subst s
    exact good_less g (fun _ h => by cases h) List.nodup_nil rfl rfl g.deliv g.keysEver (fun _ h => h)

theorem good_path {ok w v} (g : Good w) (p : Path ok w v) : Good v := by
  induction p with
  | refl => exact g
  | next _ _ s ih => exact good_step ih s

/-! ## 1. Only the signed-in person's own memories -/

/-- Every record given to the models belongs to the person who asked. -/
theorem models_get_only_own_memories {w v : World} (f : Fresh w) (p : Path Any w v) :
    ∀ h ∈ v.handed, ∀ r ∈ h.rows, r.owner = h.payload.person :=
  fun h hh => ((good_path (good_fresh f) p).handOwn h hh).1

/-- Approval needs the asking person's own session, signed in at that moment, with memories on. -/
theorem approval_needs_own_session {w v : World} {t perm : Nat} {sig : Sig} (s : step w (.submitCheck t perm sig) = some v) :
    ∃ o ∈ w.offers, o.payload.perm = perm ∧ o.session = t ∧ w.who t = some o.payload.person ∧ o.payload.person ∉ w.off ∧
      w.ownerOff = false ∧ sig.payload = o.payload ∧ (o.payload.person, sig.key) ∈ w.keys ∧ ∀ r ∈ o.rows, r ∈ w.store := by
  simp only [step] at s
  split at s
  case h_2 => cases s
  case h_1 o ho =>
    simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at s
    obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, _⟩ := s
    obtain ⟨mo, po⟩ := offer_mem ho
    refine ⟨o, mo, po, c1, who_mem c2, allowed_on c2, ?_, c3, c4, ?_⟩
    · simp [World.allowed] at c2; exact c2.1.1
    · intro r hr; rw [← c5] at hr; exact fetch_mem r (usable_sub r hr)

/-- The gateway's own second lock, `build_lane`: it refuses anything not marked with this person and this question. -/
def buildLane (person req : Nat) (person' req' : Nat) (rows : List Record) : Option (List Nat) :=
  if person' == person && req' == req && decide (rows.length ≤ 8) && rows.all (fun r => r.owner == person) then some (rows.map (·.text)) else none

theorem lane_is_own {p q p' q' : Nat} {rows : List Record} {l : List Nat} (h : buildLane p q p' q' rows = some l) :
    p' = p ∧ q' = q ∧ rows.length ≤ 8 ∧ (∀ r ∈ rows, r.owner = p) ∧ l = rows.map (·.text) := by
  simp only [buildLane, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Option.some.injEq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2.symm⟩

/-! ## 2. Nothing without that person's signature, and one use each -/

/-- Whatever the models got was signed for: by a key its own person enrolled, over this exact
question, this exact person, and these exact records. -/
theorem models_get_only_signed_memories {w v : World} (f : Fresh w) (p : Path Any w v) :
    ∀ h ∈ v.handed, ∃ e ∈ v.log, e.payload = h.payload ∧ e.sig.payload = h.payload ∧
      (h.payload.person, e.sig.key) ∈ v.everKeys ∧ h.payload.refs = h.rows.map (·.ref) := by
  intro h hh
  have g := good_path (good_fresh f) p
  obtain ⟨_, r, e, he, ee⟩ := g.handOwn h hh
  obtain ⟨s1, s2⟩ := g.logSig e he
  exact ⟨e, he, ee, s1.trans ee, ee ▸ s2, r⟩

theorem nodup_map_eq {α β : Type} {l : List α} {q : α → β} (nd : (l.map q).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (e : q a = q b) : a = b := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at nd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd e.symm (nd.1 b hb')
    · exact absurd e (nd.1 a ha')
    · exact ih nd.2 ha' hb'

/-- One permission is used at most once, and one question gets at most one. -/
theorem one_use_each {w v : World} (f : Fresh w) (p : Path Any w v) :
    (v.handed.map (·.payload.perm)).Nodup ∧ (v.log.map (·.payload.req)).Nodup ∧
      ∀ a ∈ v.handed, ∀ b ∈ v.handed, a.payload.req = b.payload.req → a = b := by
  have g := good_path (good_fresh f) p
  refine ⟨g.handPerm, g.logReq, ?_⟩
  intro a ha b hb e
  obtain ⟨_, _, x, hx, ex⟩ := g.handOwn a ha
  obtain ⟨_, _, y, hy, ey⟩ := g.handOwn b hb
  have : x = y := nodup_map_eq g.logReq hx hy (by simpa [ex, ey] using e)
  subst this
  exact nodup_map_eq g.handPerm ha hb (by simp [← ex, ← ey])

/-- An answer that used memories goes out only if, at that moment, the same person is signed in on the
same session, still allows it, and still has every one of those memories. -/
theorem answer_leaves_only_if_still_allowed {w v : World} {t p req : Nat} (s : step w (.finish t p req) = some v) :
    ∃ o ∈ w.offers, o.payload.req = req ∧ o.payload.person = p ∧ o.session = t ∧ w.who t = some p ∧ p ∉ w.off ∧
      (∀ r ∈ o.rows, r ∈ w.store ∧ r.owner = p) ∧ v.delivered = ⟨o.payload, o.rows⟩ :: w.delivered := by
  simp only [step] at s
  split at s
  case h_2 => cases s
  case h_1 o ho =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at s
    obtain ⟨c, rfl⟩ := s
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    obtain ⟨⟨⟨⟨⟨_, c1⟩, c2⟩, c3⟩, _⟩, c5⟩ := c
    refine ⟨o, List.mem_of_find?_eq_some ho, by simpa using List.find?_some ho, c1, c2, who_mem c3, allowed_on c3, ?_, rfl⟩
    intro r hr
    rw [← c5] at hr
    exact ⟨fetch_mem r (usable_sub r hr), usable_own r hr⟩

theorem delivered_was_handed {w v : World} (f : Fresh w) (p : Path Any w v) : ∀ d ∈ v.delivered, d ∈ v.handed :=
  (good_path (good_fresh f) p).deliv

/-! ## 3. Memories off -/

/-- The person's "off" has gone through: it is written down, and no question of theirs is part way to approval. -/
def Off (p : Nat) (w : World) : Prop :=
  p ∈ w.off ∧ ∀ o ∈ w.offers, o.payload.person = p → o.state = .waiting → o.checked = none

/-- This step is not that person turning memories on again. -/
def NotOn (p : Nat) (w : World) (a : Action) : Prop := ∀ t, a = .switchOn t → w.who t ≠ some p

/-- Turning it off gets there: write it down, then let waiting questions go on without memory. -/
theorem turning_off_works {w v u : World} {t p : Nat} (h : w.who t = some p) (s1 : step w (.switchOff t) = some v)
    (s2 : step v (.switchSettle p) = some u) : Off p u := by
  simp only [step, h, Option.some.injEq] at s1
  subst s1
  simp only [step, Option.some.injEq] at s2
  subst s2
  refine ⟨List.mem_cons_self, ?_⟩
  intro o ho e1 e2
  simp only [List.mem_map] at ho
  obtain ⟨o', _, rfl⟩ := ho
  split at e2
  · cases e2
  · rename_i c; split at e1
    · rename_i c'; exact absurd c' c
    · simp [e1, e2] at c

def ofP (p : Nat) (l : List Entry) : List Entry := l.filter (fun e => e.payload.person == p)
def usesOf (p : Nat) (l : List Use) : List Use := l.filter (fun e => e.payload.person == p)
def pendOf (p : Nat) (l : List Pending) : List Pending := l.filter (fun e => e.person == p)

/-- What one step can do while a person's memories are off. -/
theorem off_step {w v : World} {p : Nat} {a : Action} (g : Good w) (h : Off p w) (n : NotOn p w a) (s : step w a = some v) :
    Off p v ∧ ofP p v.log = ofP p w.log ∧ usesOf p v.delivered = usesOf p w.delivered ∧ (pendOf p v.pending).Sublist (pendOf p w.pending) := by
  obtain ⟨h1, h2⟩ := h
  cases a with
  | tick _ | ownerSwitch _ | signOut _ =>
    simp only [step, Option.some.injEq] at s; subst s; exact ⟨⟨h1, h2⟩, rfl, rfl, List.Sublist.refl _⟩
  | signIn t q =>
    simp only [step, Option.ite_none_right_eq_some, Option.some.injEq] at s; obtain ⟨_, rfl⟩ := s
    exact ⟨⟨h1, h2⟩, rfl, rfl, List.Sublist.refl _⟩
  | addKey _ _ | dropKey _ _ | write _ _ _ | delete _ _ | deleteAll _ =>
    simp only [step] at s; split at s
    · simp only [Option.some.injEq] at s; subst s; exact ⟨⟨h1, h2⟩, rfl, rfl, List.Sublist.refl _⟩
    · cases s
  | switchOff t =>
    simp only [step] at s; split at s
    · simp only [Option.some.injEq] at s; subst s; exact ⟨⟨List.mem_cons_of_mem _ h1, h2⟩, rfl, rfl, List.Sublist.refl _⟩
    · cases s
  | switchOn t =>
    simp only [step] at s; split at s
    · rename_i q hq
      simp only [Option.some.injEq] at s; subst s
      have : p ≠ q := fun e => n t rfl (e ▸ hq)
      exact ⟨⟨List.mem_filter.mpr ⟨h1, by simpa using this⟩, h2⟩, rfl, rfl, List.Sublist.refl _⟩
    · cases s
  | switchSettle q =>
    simp only [step, Option.some.injEq] at s; subst s
    refine ⟨⟨h1, ?_⟩, rfl, rfl, List.Sublist.refl _⟩
    intro o ho e1 e2
    simp only [List.mem_map] at ho
    obtain ⟨o', ho', rfl⟩ := ho
    split at e2
    · cases e2
    · rename_i c; simp only [c] at e1 ⊢; exact h2 o' ho' e1 e2
  | keepCheck t q x text =>
    simp only [step, Option.ite_none_right_eq_some, Option.some.injEq] at s; obtain ⟨c, rfl⟩ := s
    have : q ≠ p := fun e => allowed_on c (e ▸ h1)
    exact ⟨⟨h1, h2⟩, rfl, rfl, by simp [pendOf, List.filter_append, this]⟩
  | keepWrite i =>
    simp only [step] at s; split at s
    · simp only [Option.some.injEq] at s; subst s
      exact ⟨⟨h1, h2⟩, rfl, rfl, (List.eraseIdx_sublist _ _).filter _⟩
    · cases s
  | offer t q perm req question found sawOn =>
    simp only [step, Option.ite_none_right_eq_some, Option.some.injEq] at s; obtain ⟨_, rfl⟩ := s
    refine ⟨⟨h1, ?_⟩, rfl, rfl, List.Sublist.refl _⟩
    intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · exact h2 o ho
    · rw [List.mem_singleton.mp ho]; exact fun _ _ => rfl
  | submitCheck t perm sig =>
    simp only [step] at s
    split at s
    case h_2 => cases s
    case h_1 o ho =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true] at s; obtain ⟨c, rfl⟩ := s
      have c2 := allowed_on c.1.1.1.2
      obtain ⟨mo, po⟩ := offer_mem ho
      refine ⟨⟨h1, ?_⟩, rfl, rfl, List.Sublist.refl _⟩
      intro x hx e1 e2
      rcases mem_change hx with hx | ⟨y, hy, e, rfl⟩
      · exact h2 x hx.1 e1 e2
      · have : y = o := same_offer g.perms hy mo (e.trans po.symm)
        subst this
        exact absurd (e1 ▸ h1) c2
  | submitCommit perm =>
    simp only [step] at s
    split at s
    case h_2 => cases s
    case h_1 o ho =>
      split at s
      case h_2 => cases s
      case h_1 sig hs =>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at s; obtain ⟨c, rfl⟩ := s
        obtain ⟨mo, po⟩ := offer_mem ho
        have np : o.payload.person ≠ p := fun e => by have := h2 o mo e c.1.1; rw [hs] at this; cases this
        refine ⟨⟨h1, ?_⟩, by simp [ofP, np], rfl, List.Sublist.refl _⟩
        intro x hx e1 e2
        rcases mem_change hx with hx | ⟨y, hy, e, rfl⟩
        · exact h2 x hx.1 e1 e2
        · cases e2
  | decline t perm =>
    simp only [step] at s
    split at s
    case h_2 => cases s
    case h_1 o ho =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at s; obtain ⟨c, rfl⟩ := s
      refine ⟨⟨h1, ?_⟩, rfl, rfl, List.Sublist.refl _⟩
      intro x hx e1 e2
      rcases mem_change hx with hx | ⟨y, hy, e, rfl⟩
      · exact h2 x hx.1 e1 e2
      · cases e2
  | giveUp perm =>
    simp only [step] at s
    split at s
    case h_2 => cases s
    case h_1 o ho =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at s; obtain ⟨c, rfl⟩ := s
      exact ⟨⟨h1, fun x hx => h2 x (List.mem_filter.mp hx).1⟩, rfl, rfl, List.Sublist.refl _⟩
  | handOver perm =>
    simp only [step] at s
    split at s
    case h_2 => cases s
    case h_1 o ho =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at s; obtain ⟨c, rfl⟩ := s
      refine ⟨⟨h1, ?_⟩, rfl, rfl, List.Sublist.refl _⟩
      intro x hx e1 e2
      rcases mem_change hx with hx | ⟨y, hy, e, rfl⟩
      · exact h2 x hx.1 e1 e2
      · exact h2 y hy e1 e2
  | finish t q req =>
    obtain ⟨o, mo, _, op, _, _, no, _, ed⟩ := answer_leaves_only_if_still_allowed s
    simp only [step] at s
    split at s
    case h_2 => cases s
    case h_1 o' ho =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at s; obtain ⟨c, rfl⟩ := s
      have np : o.payload.person ≠ p := fun e => no (op ▸ e ▸ h1)
      refine ⟨⟨h1, fun x hx => h2 x (List.mem_filter.mp hx).1⟩, rfl, ?_, List.Sublist.refl _⟩
      rw [ed]; simp [usesOf, np]
  | close req =>
    simp only [step, Option.some.injEq] at s; subst s
    exact ⟨⟨h1, fun x hx => h2 x (List.mem_filter.mp hx).1⟩, rfl, rfl, List.Sublist.refl _⟩
  | restart =>
    simp only [step, Option.some.injEq] at s; subst s
    exact ⟨⟨h1, fun _ h => by cases h⟩, rfl, rfl, List.nil_sublist _⟩

/-- From the moment "off" has gone through until that person turns memories on again: no permission is
approved for them, no answer that used their memories goes out, and no further prompt of theirs is accepted for keeping. -/
theorem off_means_off {w v : World} {p : Nat} (g : Good w) (h : Off p w) (run : Path (NotOn p) w v) :
    ofP p v.log = ofP p w.log ∧ usesOf p v.delivered = usesOf p w.delivered ∧ (pendOf p v.pending).Sublist (pendOf p w.pending) := by
  have : Good v ∧ Off p v ∧ ofP p v.log = ofP p w.log ∧ usesOf p v.delivered = usesOf p w.delivered ∧ (pendOf p v.pending).Sublist (pendOf p w.pending) := by
    induction run with
    | refl => exact ⟨g, h, rfl, rfl, List.Sublist.refl _⟩
    | next _ n s ih =>
      obtain ⟨g', h', a, b, c⟩ := ih
      obtain ⟨h2, a2, b2, c2⟩ := off_step g' h' n s
      exact ⟨good_step g' s, h2, a2.trans a, b2.trans b, c2.trans c⟩
  exact this.2.2

/-- The limit of `off_means_off`: a prompt which has already passed its check can still be written just after "off". -/
theorem prompt_on_its_way_can_land : ∃ w v : World, Off 1 w ∧ step w (.keepWrite 0) = some v ∧ v.store ≠ w.store :=
  ⟨{ off := [1], pending := [⟨1, 1, 1⟩] }, _, ⟨by decide, by intro o h; cases h⟩, rfl, by decide⟩

/-! ## 4. A prompt is saved only for the person who typed it -/

theorem mem_add {w : World} {p x text : Nat} {r : Record} (h : r ∈ w.add p x text) : r ∈ w.store ∨ r = ⟨p, x, text, true, none, w.now⟩ := by
  unfold World.add at h; split at h
  · exact Or.inl h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_singleton.mp h)

/-- Text is only ever recorded as typed by the person signed in on the session that sent it. -/
theorem typed_by_signed_in_person {w v : World} {a : Action} (s : step w a = some v) :
    ∀ x ∈ v.typed, x ∈ w.typed ∨ ∃ t, w.who t = some x.1 := by
  intro x hx
  cases a with
  | write t _ text =>
    simp only [step] at s; split at s
    · rename_i q hq; simp only [Option.some.injEq] at s; subst s
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr ⟨t, hq⟩
      · exact Or.inl hx
    · cases s
  | keepCheck t q _ text =>
    simp only [step, Option.ite_none_right_eq_some, Option.some.injEq] at s; obtain ⟨c, rfl⟩ := s
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr ⟨t, who_mem c⟩
    · exact Or.inl hx
  | _ =>
    simp only [step] at s
    repeat' split at s
    all_goals first
      | (cases s; done)
      | (simp only [Option.some.injEq] at s; subst s; exact Or.inl hx)

/-- Everything saved was there at the start, or its owner typed exactly those words. -/
theorem saved_only_for_its_author {w v : World} (f : Fresh w) (run : Path Any w v) :
    ∀ r ∈ v.store, r ∈ w.store ∨ (r.owner, r.text) ∈ v.typed := by
  have : (∀ r ∈ v.store, r ∈ w.store ∨ (r.owner, r.text) ∈ v.typed) ∧ ∀ k ∈ v.pending, (k.person, k.text) ∈ v.typed := by
    induction run with
    | refl => exact ⟨fun _ h => Or.inl h, by simp [f.pending]⟩
    | @next v u a _ _ s ih =>
      obtain ⟨i1, i2⟩ := ih
      cases a with
      | write t x text =>
        simp only [step] at s; split at s
        · simp only [Option.some.injEq] at s; subst s
          refine ⟨?_, fun k hk => List.mem_cons_of_mem _ (i2 k hk)⟩
          intro r hr
          rcases mem_add hr with hr | rfl
          · exact (i1 r hr).imp id (List.mem_cons_of_mem _)
          · exact Or.inr List.mem_cons_self
        · cases s
      | keepCheck t q x text =>
        simp only [step, Option.ite_none_right_eq_some, Option.some.injEq] at s; obtain ⟨c, rfl⟩ := s
        refine ⟨fun r hr => (i1 r hr).imp id (List.mem_cons_of_mem _), ?_⟩
        intro k hk
        rcases List.mem_append.mp hk with hk | hk
        · exact List.mem_cons_of_mem _ (i2 k hk)
        · rw [List.mem_singleton.mp hk]; exact List.mem_cons_self
      | keepWrite i =>
        simp only [step] at s; split at s
        · rename_i k hk
          simp only [Option.some.injEq] at s; subst s
          refine ⟨?_, fun k hk => i2 k ((List.eraseIdx_sublist _ _).subset hk)⟩
          intro r hr
          rcases mem_add hr with hr | rfl
          · exact i1 r hr
          · exact Or.inr (i2 k (List.mem_of_getElem? hk))
        · cases s
      | delete t x =>
        simp only [step] at s; split at s
        · simp only [Option.some.injEq] at s; subst s
          exact ⟨fun r hr => i1 r (List.mem_filter.mp hr).1, i2⟩
        · cases s
      | deleteAll t =>
        simp only [step] at s; split at s
        · simp only [Option.some.injEq] at s; subst s
          exact ⟨fun r hr => i1 r (List.mem_filter.mp hr).1, i2⟩
        · cases s
      | restart =>
        simp only [step, Option.some.injEq] at s; subst s
        exact ⟨i1, fun _ h => by cases h⟩
      | _ =>
        simp only [step] at s
        repeat' split at s
        all_goals first
          | (cases s; done)
          | (simp only [Option.some.injEq] at s; subst s; exact ⟨i1, i2⟩)
  exact this.1

/-! ## 5. A deleted memory cannot come back by itself -/

/-- Deleted: not in the store, and not a prompt that was already on its way in. -/
def Gone (p x : Nat) (w : World) : Prop :=
  (∀ r ∈ w.store, ¬(r.owner = p ∧ r.ref = x)) ∧ ∀ k ∈ w.pending, ¬(k.person = p ∧ k.ref = x)

/-- This step is not that person sending or writing the very same thing again. -/
def NotAgain (p x : Nat) (w : World) (a : Action) : Prop :=
  (∀ t text, a = .write t x text → w.who t ≠ some p) ∧ ∀ t text, a ≠ .keepCheck t p x text

theorem delete_works {w v : World} {t p x : Nat} (h : w.who t = some p) (s : step w (.delete t x) = some v) :
    ∀ r ∈ v.store, ¬(r.owner = p ∧ r.ref = x) := by
  simp only [step, h, Option.some.injEq] at s; subst s
  intro r hr ⟨a, b⟩
  have := (List.mem_filter.mp hr).2
  simp [a, b] at this

theorem delete_all_works {w v : World} {t p : Nat} (h : w.who t = some p) (s : step w (.deleteAll t) = some v) :
    ∀ r ∈ v.store, r.owner ≠ p := by
  simp only [step, h, Option.some.injEq] at s; subst s
  intro r hr a
  have := (List.mem_filter.mp hr).2
  simp [a] at this

/-- Only the owner can delete: every other person's records are untouched. -/
theorem delete_leaves_others {w v : World} {t x : Nat} {q : Nat} (h : w.who t ≠ some q) (s : step w (.delete t x) = some v) :
    ∀ r ∈ w.store, r.owner = q → r ∈ v.store := by
  simp only [step] at s; split at s
  · rename_i p hp; simp only [Option.some.injEq] at s; subst s
    intro r hr e
    refine List.mem_filter.mpr ⟨hr, ?_⟩
    have : r.owner ≠ p := fun e' => h (by rw [hp, ← e', e])
    simp [this]
  · cases s

theorem gone_stays_gone {w v : World} {p x : Nat} (h : Gone p x w) (run : Path (NotAgain p x) w v) : Gone p x v := by
  induction run with
  | refl => exact h
  | @next v u a _ n s ih =>
    obtain ⟨i1, i2⟩ := ih
    cases a with
    | write t y text =>
      simp only [step] at s; split at s
      · rename_i q hq; simp only [Option.some.injEq] at s; subst s
        refine ⟨?_, i2⟩
        intro r hr
        rcases mem_add hr with hr | rfl
        · exact i1 r hr
        · rintro ⟨rfl, rfl⟩; exact n.1 t text rfl hq
      · cases s
    | keepCheck t q y text =>
      simp only [step, Option.ite_none_right_eq_some, Option.some.injEq] at s; obtain ⟨c, rfl⟩ := s
      refine ⟨i1, ?_⟩
      intro k hk
      rcases List.mem_append.mp hk with hk | hk
      · exact i2 k hk
      · rw [List.mem_singleton.mp hk]; rintro ⟨rfl, rfl⟩; exact n.2 t text rfl
    | keepWrite i =>
      simp only [step] at s; split at s
      · rename_i k hk
        simp only [Option.some.injEq] at s; subst s
        refine ⟨?_, fun k hk => i2 k ((List.eraseIdx_sublist _ _).subset hk)⟩
        intro r hr
        rcases mem_add hr with hr | rfl
        · exact i1 r hr
        · exact i2 k (List.mem_of_getElem? hk)
      · cases s
    | delete t y =>
      simp only [step] at s; split at s
      · simp only [Option.some.injEq] at s; subst s
        exact ⟨fun r hr => i1 r (List.mem_filter.mp hr).1, i2⟩
      · cases s
    | deleteAll t =>
      simp only [step] at s; split at s
      · simp only [Option.some.injEq] at s; subst s
        exact ⟨fun r hr => i1 r (List.mem_filter.mp hr).1, i2⟩
      · cases s
    | restart =>
      simp only [step, Option.some.injEq] at s; subst s
      exact ⟨i1, fun _ h => by cases h⟩
    | _ =>
      simp only [step] at s
      repeat' split at s
      all_goals first
        | (cases s; done)
        | (simp only [Option.some.injEq] at s; subst s; exact ⟨i1, i2⟩)

/-- After it is deleted, no approval check that includes it can pass, and no answer that used it can go out. -/
theorem deleted_is_not_used {w v u : World} {p x : Nat} (h : Gone p x w) (run : Path (NotAgain p x) w v) :
    (∀ t perm sig, step v (.submitCheck t perm sig) = some u → ∃ o ∈ v.offers, o.payload.perm = perm ∧ ¬(o.payload.person = p ∧ ∃ r ∈ o.rows, r.owner = p ∧ r.ref = x)) ∧
    (∀ t q req, step v (.finish t q req) = some u → ∃ d, u.delivered = d :: v.delivered ∧ ∀ r ∈ d.rows, ¬(r.owner = p ∧ r.ref = x)) := by
  obtain ⟨g1, _⟩ := gone_stays_gone h run
  constructor
  · intro t perm sig s
    obtain ⟨o, mo, po, _, _, _, _, _, _, inStore⟩ := approval_needs_own_session s
    exact ⟨o, mo, po, fun ⟨_, r, hr, e⟩ => g1 r (inStore r hr) e⟩
  · intro t q req s
    obtain ⟨o, _, _, _, _, _, _, inStore, ed⟩ := answer_leaves_only_if_still_allowed s
    exact ⟨_, ed, fun r hr e => g1 r (inStore r hr).1 e⟩

end ALLIS.MemoryPath

#print axioms ALLIS.MemoryPath.models_get_only_own_memories
#print axioms ALLIS.MemoryPath.lane_is_own
#print axioms ALLIS.MemoryPath.models_get_only_signed_memories
#print axioms ALLIS.MemoryPath.one_use_each
#print axioms ALLIS.MemoryPath.answer_leaves_only_if_still_allowed
#print axioms ALLIS.MemoryPath.delivered_was_handed
#print axioms ALLIS.MemoryPath.turning_off_works
#print axioms ALLIS.MemoryPath.off_means_off
#print axioms ALLIS.MemoryPath.typed_by_signed_in_person
#print axioms ALLIS.MemoryPath.saved_only_for_its_author
#print axioms ALLIS.MemoryPath.delete_works
#print axioms ALLIS.MemoryPath.delete_all_works
#print axioms ALLIS.MemoryPath.delete_leaves_others
#print axioms ALLIS.MemoryPath.gone_stays_gone
#print axioms ALLIS.MemoryPath.deleted_is_not_used
#print axioms ALLIS.MemoryPath.prompt_on_its_way_can_land
