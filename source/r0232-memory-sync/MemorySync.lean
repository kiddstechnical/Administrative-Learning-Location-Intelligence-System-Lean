/-
ALLIS memory sync, release R0232.

A step-by-step model of the two copies of H_people: `memory_main.py`
(PostgreSQL, the main copy) and `memory_keeper.py` (Chroma, the duplicate).
People, record names, collections, and locked texts are numbers. Each write to
either store is one step, so a power cut can fall between any two of them.
Two people may share one Chroma collection, as in the real store.
-/
namespace ALLIS.MemorySync

/-- One row in Chroma. `alone` marks a row saved while PostgreSQL was away. -/
structure Row where
  owner : Nat
  text : Nat
  alone : Bool
deriving DecidableEq, Repr

/-- Everything both stores know about one person's one record. -/
structure Cell where
  main : Option Nat
  gone : Bool
  dup : Option (Nat × Bool)
deriving DecidableEq, Repr

structure World where
  main : Nat → Nat → Option Nat
  gone : Nat → Nat → Bool
  chroma : Nat → Nat → Option Row

/- `coll p` is the collection for person `p`. Nothing says two people have different ones. -/
variable (coll : Nat → Nat)

def view (p : Nat) : Option Row → Option (Nat × Bool)
  | some r => if r.owner = p then some (r.text, r.alone) else none
  | none => none

def World.cell (w : World) (p i : Nat) : Cell := ⟨w.main p i, w.gone p i, view p (w.chroma (coll p) i)⟩

/-- Chroma never lets one person's write replace a row carrying another name. -/
def slot (p : Nat) (old : Option Row) (new : Option (Nat × Bool)) : Option Row :=
  match old with
  | some r => if r.owner = p then new.map (fun x => ⟨p, x.1, x.2⟩) else some r
  | none => new.map (fun x => ⟨p, x.1, x.2⟩)

def World.put (w : World) (p i : Nat) (c : Cell) : World where
  main q j := if q = p ∧ j = i then c.main else w.main q j
  gone q j := if q = p ∧ j = i then c.gone else w.gone q j
  chroma k j := if k = coll p ∧ j = i then slot p (w.chroma k j) c.dup else w.chroma k j

def World.on (w : World) (p i : Nat) (f : Cell → Cell) : World := w.put coll p i (f (w.cell coll p i))

/- The four kinds of write inside `agree`, in the order the program makes them. -/

/-- In Chroma only: copied to PostgreSQL, unless the person deleted it before it was saved. -/
def toMain (c : Cell) : Cell :=
  match c.main, c.dup with
  | none, some (d, a) => if !c.gone || a then { c with main := some d, gone := false } else c
  | _, _ => c

/-- Deleted, marked, or different: the duplicate lets go. -/
def dropBad (c : Cell) : Cell :=
  match c.main, c.dup with
  | some v, some (d, a) => if a || v != d then { c with dup := none } else c
  | none, some (_, a) => if c.gone && !a then { c with dup := none } else c
  | _, none => c

/-- In PostgreSQL only: copied to Chroma. -/
def toDup (c : Cell) : Cell :=
  match c.main, c.dup with
  | some v, none => { c with dup := some (v, false) }
  | _, _ => c

/-- Chroma let go, so the note about the deletion can go as well. -/
def settle (c : Cell) : Cell := if c.main.isSome || c.dup.isNone then { c with gone := false } else c

def fix (c : Cell) : Cell := settle (toDup (dropBad (toMain c)))

def World.each (w : World) (p : Nat) (names : List Nat) (f : Cell → Cell) : World :=
  names.foldl (fun w i => w.on coll p i f) w

/-- The whole repair for one person. -/
def World.agree (w : World) (p : Nat) (names : List Nat) : World :=
  (((w.each coll p names toMain).each coll p names dropBad).each coll p names toDup).each coll p names settle

/-- Both copies hold the same thing, with no marks left over. -/
def Same (c : Cell) : Prop := c.dup = c.main.map (fun v => (v, false)) ∧ c.gone = false
instance (c : Cell) : Decidable (Same c) := inferInstanceAs (Decidable (_ ∧ _))

/-- What the person has, whichever store knows it. -/
def truth (c : Cell) : Option Nat :=
  match c.main, c.dup with
  | some v, _ => some v
  | none, some (d, a) => if c.gone && !a then none else some d
  | none, none => none

inductive Action
  | toMain (p i : Nat)
  | dropBad (p i : Nat)
  | toDup (p i : Nat)
  | settle (p i : Nat)
  /-- the person saves, PostgreSQL first -/
  | save (p i text : Nat)
  /-- the person saves while PostgreSQL is away: an old duplicate goes, then the new one is written -/
  | clearAlone (p i : Nat)
  | saveAlone (p i text : Nat)
  /-- the person deletes, only after a finished repair -/
  | delete (p i : Nat)
  /-- Chroma loses or damages a row PostgreSQL also has -/
  | damage (p i : Nat) (left : Option Nat)
deriving DecidableEq, Repr

def Action.who : Action → Nat × Nat
  | .toMain p i | .dropBad p i | .toDup p i | .settle p i | .save p i _ | .clearAlone p i | .saveAlone p i _ | .delete p i | .damage p i _ => (p, i)

def Action.isRepair : Action → Bool
  | .toMain .. | .dropBad .. | .toDup .. | .settle .. => true
  | _ => false

def Action.isSave : Action → Bool
  | .save .. | .saveAlone .. => true
  | _ => false

/-- The person's own save or delete. -/
def Action.isOwn : Action → Bool
  | .save .. | .saveAlone .. | .clearAlone .. | .delete .. => true
  | _ => false

/-- What one write does to one record. `none` means the program never makes that write there. -/
def act (c : Cell) : Action → Option Cell
  | .toMain .. => if toMain c = c then none else some (toMain c)
  | .dropBad .. => if dropBad c = c then none else some (dropBad c)
  | .toDup .. => if toDup c = c then none else some (toDup c)
  | .settle .. => if c.main.isSome || c.dup.isNone then some (settle c) else none
  | .save _ _ v => if c.main.isNone then some { c with main := some v, gone := false } else none
  | .clearAlone .. => if c.dup.isSome then some { c with dup := none } else none
  | .saveAlone _ _ v => if c.dup.isNone then some { c with dup := some (v, true) } else none
  | .delete .. => if c.main.isSome && decide (Same c) then some { c with main := none, gone := true } else none
  | .damage _ _ x => if c.main.isSome then some { c with dup := x.map (fun d => (d, false)) } else none

def World.step (w : World) (a : Action) : Option World :=
  (act (w.cell coll a.who.1 a.who.2) a).map (w.put coll a.who.1 a.who.2)

def World.run (w : World) : List Action → Option World
  | [] => some w
  | a :: as => (w.step coll a).bind (fun w => w.run as)

/-- Record names are made with the person's own key, so `whose` can say who made one. -/
structure Tidy (whose : Nat → Nat) (w : World) : Prop where
  rows : ∀ k i r, w.chroma k i = some r → whose i = r.owner
  main : ∀ p i, w.main p i ≠ none → whose i = p

def Action.fair (whose : Nat → Nat) (a : Action) : Prop := whose a.who.2 = a.who.1

/- ONE RECORD -/

theorem fix_same (c : Cell) : Same (fix c) := by
  obtain ⟨m, g, d⟩ := c
  rcases m with _ | v <;> rcases d with _ | ⟨d, a⟩ <;> cases g <;> try cases a
  all_goals first
    | (simp [fix, toMain, dropBad, toDup, settle, Same]; done)
    | (by_cases h : v = d <;> simp [fix, toMain, dropBad, toDup, settle, Same, h])

theorem fix_main (c : Cell) : (fix c).main = truth c := by
  obtain ⟨m, g, d⟩ := c
  rcases m with _ | v <;> rcases d with _ | ⟨d, a⟩ <;> cases g <;> try cases a
  all_goals first
    | (simp [fix, toMain, dropBad, toDup, settle, truth]; done)
    | (by_cases h : v = d <;> simp [fix, toMain, dropBad, toDup, settle, truth, h])

theorem fix_of_same (c : Cell) (h : Same c) : fix c = c := by
  obtain ⟨m, g, d⟩ := c
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  subst h1 h2
  cases m <;> simp [fix, toMain, dropBad, toDup, settle]

theorem truth_of_same (c : Cell) (h : Same c) : truth c = c.main := by rw [← fix_main, fix_of_same c h]

/-- PostgreSQL never shows a record the person no longer has. -/
theorem main_none_of_truth (c : Cell) (h : truth c = none) : c.main = none := by
  obtain ⟨m, g, d⟩ := c
  cases m <;> simp_all [truth]

theorem act_repair_truth (c d : Cell) (a : Action) (hr : a.isRepair = true) (h : act c a = some d) : truth d = truth c := by
  obtain ⟨m, g, e⟩ := c
  cases a <;> simp [Action.isRepair] at hr
  all_goals
    rcases m with _ | v <;> rcases e with _ | ⟨x, b⟩ <;> cases g <;> try cases b
  all_goals
    simp only [act, toMain, dropBad, toDup, settle] at h
    (try split at h) <;> simp_all <;> (try subst h) <;> simp_all [truth]
  all_goals (try split at h) <;> simp_all <;> (try subst h) <;> simp_all [truth]

theorem act_damage_truth (c d : Cell) (p i : Nat) (x : Option Nat) (h : act c (.damage p i x) = some d) : truth d = truth c := by
  obtain ⟨m, g, e⟩ := c
  cases m <;> simp [act] at h
  subst h; simp [truth]

theorem act_save_truth (c d : Cell) (p i v : Nat) (h : act c (.save p i v) = some d) : truth d = some v := by
  obtain ⟨m, g, e⟩ := c
  cases m <;> simp [act] at h
  subst h; simp [truth]

theorem act_saveAlone_truth (c d : Cell) (p i v : Nat) (h : act c (.saveAlone p i v) = some d) : truth d ≠ none := by
  obtain ⟨m, g, e⟩ := c
  cases m <;> cases e <;> simp [act] at h <;> subst h <;> simp [truth]

theorem act_delete_truth (c d : Cell) (p i : Nat) (h : act c (.delete p i) = some d) : truth d = none := by
  obtain ⟨m, g, e⟩ := c
  cases m <;> simp [act, Same] at h
  obtain ⟨h1, h3⟩ := h
  have h2 := of_decide_eq_true h1
  rw [← h3]; simp [truth, h2.1]

theorem act_clear_none (c d : Cell) (p i : Nat) (h : act c (.clearAlone p i) = some d) (t : truth c = none) : truth d = none := by
  obtain ⟨m, g, e⟩ := c
  cases m <;> cases e <;> simp [act] at h
  · subst h; simp [truth]
  · simp [truth] at t

/- BOTH STORES -/

theorem view_slot (p : Nat) (old : Option Row) (new : Option (Nat × Bool)) (h : ∀ r, old = some r → r.owner = p) :
    view p (slot p old new) = new := by
  cases old with
  | none => cases new <;> simp [slot, view]
  | some r => cases new <;> simp [slot, view, h r rfl]

theorem view_slot_other (p q : Nat) (old : Option Row) (new : Option (Nat × Bool)) (h : q ≠ p) :
    view q (slot p old new) = view q old := by
  cases old with
  | none => cases new <;> simp [slot, view, Ne.symm h]
  | some r =>
    by_cases hr : r.owner = p
    · cases new <;> simp [slot, view, hr, Ne.symm h]
    · simp [slot, hr]

theorem put_other (w : World) (p i q j : Nat) (c : Cell) (h : ¬(q = p ∧ j = i)) :
    (w.put coll p i c).cell coll q j = w.cell coll q j := by
  simp only [World.cell, World.put, h, ite_false]
  by_cases hk : coll q = coll p ∧ j = i
  · have hq : q ≠ p := fun e => h ⟨e, hk.2⟩
    rw [ite_eq_left hk, view_slot_other p q _ _ hq]
  · rw [ite_eq_right hk]

theorem put_self (w : World) (whose : Nat → Nat) (t : Tidy whose w) (p i : Nat) (c : Cell) (hi : whose i = p) :
    (w.put coll p i c).cell coll p i = c := by
  simp only [World.cell, World.put, and_self, ite_true]
  rw [view_slot p _ _ (fun r hr => by rw [← t.rows _ _ r hr]; exact hi)]

/-- No row with another person's name on it is ever changed, in any collection, whatever is written. -/
theorem put_keeps_rows (w : World) (p i k j : Nat) (c : Cell) (r : Row) (h : w.chroma k j = some r) (hr : r.owner ≠ p) :
    (w.put coll p i c).chroma k j = some r := by
  simp only [World.put]
  split
  · simp [slot, h, hr]
  · exact h

theorem put_tidy (w : World) (whose : Nat → Nat) (t : Tidy whose w) (p i : Nat) (c : Cell) (hi : whose i = p) :
    Tidy whose (w.put coll p i c) := by
  constructor
  · intro k j r h
    simp only [World.put] at h
    split at h
    · rename_i hk
      cases ho : w.chroma k j with
      | none =>
        rw [ho] at h
        cases hd : c.dup with
        | none => simp [slot, hd] at h
        | some x => simp [slot, hd] at h; subst h; rw [hk.2]; exact hi
      | some o =>
        rw [ho] at h
        by_cases hop : o.owner = p
        · cases hd : c.dup with
          | none => simp [slot, hd, hop] at h
          | some x => simp [slot, hd, hop] at h; subst h; rw [hk.2]; exact hi
        · simp [slot, hop] at h; subst h; exact t.rows _ _ _ ho
    · exact t.rows _ _ _ h
  · intro q j h
    simp only [World.put] at h
    split at h
    · rename_i hk; rw [hk.1, hk.2]; exact hi
    · exact t.main _ _ h

/- THE WHOLE REPAIR -/

theorem each_tidy (whose : Nat → Nat) (p : Nat) (f : Cell → Cell) (names : List Nat) (hn : ∀ i ∈ names, whose i = p) :
    ∀ w : World, Tidy whose w → Tidy whose (w.each coll p names f) := by
  induction names with
  | nil => intro w t; exact t
  | cons a as ih =>
    intro w t
    exact ih (fun i hi => hn i (List.mem_cons_of_mem _ hi)) _ (put_tidy coll w whose t p a _ (hn a (List.mem_cons_self ..)))

theorem each_other (p : Nat) (f : Cell → Cell) (names : List Nat) (q j : Nat) (h : q ≠ p ∨ j ∉ names) :
    ∀ w : World, (w.each coll p names f).cell coll q j = w.cell coll q j := by
  induction names with
  | nil => intro w; rfl
  | cons a as ih =>
    intro w
    have h1 : q ≠ p ∨ j ∉ as := h.imp id (fun x y => x (List.mem_cons_of_mem _ y))
    show (World.each coll (w.on coll p a f) p as f).cell coll q j = _
    rw [ih h1]
    exact put_other coll w p a q j _ (fun e => h.elim (fun x => x e.1) (fun x => x (e.2 ▸ List.mem_cons_self ..)))

theorem each_mem (whose : Nat → Nat) (p : Nat) (f : Cell → Cell) (hf : ∀ c, f (f c) = f c) (names : List Nat)
    (hn : ∀ i ∈ names, whose i = p) (j : Nat) (hj : j ∈ names) :
    ∀ w : World, Tidy whose w → (w.each coll p names f).cell coll p j = f (w.cell coll p j) := by
  induction names with
  | nil => cases hj
  | cons a as ih =>
    intro w t
    have ha := hn a (List.mem_cons_self ..)
    have t1 := put_tidy coll w whose t p a (f (w.cell coll p a)) ha
    show (World.each coll (w.on coll p a f) p as f).cell coll p j = _
    by_cases hm : j ∈ as
    · rw [show (World.on coll w p a f) = w.put coll p a (f (w.cell coll p a)) from rfl, ih (fun i hi => hn i (List.mem_cons_of_mem _ hi)) hm _ t1]
      by_cases e : j = a
      · subst e; rw [put_self coll w whose t p j _ ha, hf]
      · rw [put_other coll w p a p j _ (fun x => e x.2)]
    · have e : j = a := (List.mem_cons.mp hj).resolve_right hm
      subst e
      rw [each_other coll p f as p j (Or.inr hm), World.on, put_self coll w whose t p j _ ha]

theorem toMain_twice (c : Cell) : toMain (toMain c) = toMain c := by
  obtain ⟨m, g, d⟩ := c
  rcases m with _ | v <;> rcases d with _ | ⟨d, a⟩ <;> cases g <;> try cases a
  all_goals simp [toMain]
theorem dropBad_twice (c : Cell) : dropBad (dropBad c) = dropBad c := by
  obtain ⟨m, g, d⟩ := c
  rcases m with _ | v <;> rcases d with _ | ⟨d, a⟩ <;> cases g <;> try cases a
  all_goals first
    | (simp [dropBad]; done)
    | (by_cases h : v = d <;> simp [dropBad, h])
theorem toDup_twice (c : Cell) : toDup (toDup c) = toDup c := by
  obtain ⟨m, g, d⟩ := c
  cases m <;> cases d <;> simp [toDup]
theorem settle_twice (c : Cell) : settle (settle c) = settle c := by
  obtain ⟨m, g, d⟩ := c
  cases m <;> cases d <;> simp [settle]

theorem agree_mem (whose : Nat → Nat) (w : World) (t : Tidy whose w) (p : Nat) (names : List Nat)
    (hn : ∀ i ∈ names, whose i = p) (j : Nat) (hj : j ∈ names) :
    (w.agree coll p names).cell coll p j = fix (w.cell coll p j) := by
  have t1 := each_tidy coll whose p toMain names hn w t
  have t2 := each_tidy coll whose p dropBad names hn _ t1
  have t3 := each_tidy coll whose p toDup names hn _ t2
  simp only [World.agree]
  rw [each_mem coll whose p settle settle_twice names hn j hj _ t3, each_mem coll whose p toDup toDup_twice names hn j hj _ t2,
    each_mem coll whose p dropBad dropBad_twice names hn j hj _ t1, each_mem coll whose p toMain toMain_twice names hn j hj _ t]
  rfl

theorem agree_other (w : World) (p : Nat) (names : List Nat) (q j : Nat) (h : q ≠ p ∨ j ∉ names) :
    (w.agree coll p names).cell coll q j = w.cell coll q j := by
  simp only [World.agree]
  rw [each_other coll p _ names q j h, each_other coll p _ names q j h, each_other coll p _ names q j h, each_other coll p _ names q j h]

theorem agree_tidy (whose : Nat → Nat) (w : World) (t : Tidy whose w) (p : Nat) (names : List Nat) (hn : ∀ i ∈ names, whose i = p) :
    Tidy whose (w.agree coll p names) :=
  each_tidy coll whose p _ names hn _ (each_tidy coll whose p _ names hn _ (each_tidy coll whose p _ names hn _ (each_tidy coll whose p _ names hn _ t)))

/- RULE 1: after a repair, the two copies match, and they hold what the person has. -/
theorem copies_match (whose : Nat → Nat) (w : World) (t : Tidy whose w) (p : Nat) (names : List Nat)
    (hn : ∀ i ∈ names, whose i = p) (j : Nat) (hj : j ∈ names) :
    Same ((w.agree coll p names).cell coll p j) ∧ ((w.agree coll p names).cell coll p j).main = truth (w.cell coll p j) := by
  rw [agree_mem coll whose w t p names hn j hj]
  exact ⟨fix_same _, fix_main _⟩

/- RULE 2: repairing twice is the same as repairing once, for every person and every record. -/
theorem repair_twice (whose : Nat → Nat) (w : World) (t : Tidy whose w) (p : Nat) (names : List Nat)
    (hn : ∀ i ∈ names, whose i = p) (q j : Nat) :
    ((w.agree coll p names).agree coll p names).cell coll q j = (w.agree coll p names).cell coll q j := by
  by_cases h : q = p ∧ j ∈ names
  · obtain ⟨rfl, hj⟩ := h
    rw [agree_mem coll whose _ (agree_tidy coll whose w t q names hn) q names hn j hj]
    exact fix_of_same _ (copies_match coll whose w t q names hn j hj).1
  · exact agree_other coll _ p names q j (Classical.or_iff_not_imp_left.mpr fun x y => h ⟨Classical.not_not.mp x, y⟩)

/- RULE 4: one person's repair touches nobody else, even inside a shared collection. -/
theorem others_untouched (w : World) (p : Nat) (names : List Nat) (q j : Nat) (h : q ≠ p) :
    (w.agree coll p names).cell coll q j = w.cell coll q j := agree_other coll w p names q j (Or.inl h)

theorem each_keeps_rows (p : Nat) (f : Cell → Cell) (names : List Nat) (k j : Nat) (r : Row) (hr : r.owner ≠ p) :
    ∀ w : World, w.chroma k j = some r → (w.each coll p names f).chroma k j = some r := by
  induction names with
  | nil => intro w h; exact h
  | cons a as ih => intro w h; exact ih _ (put_keeps_rows coll w p a k j _ r h hr)

theorem others_rows_untouched (w : World) (p : Nat) (names : List Nat) (k j : Nat) (r : Row) (h : w.chroma k j = some r) (hr : r.owner ≠ p) :
    (w.agree coll p names).chroma k j = some r :=
  each_keeps_rows coll p _ names k j r hr _ (each_keeps_rows coll p _ names k j r hr _
    (each_keeps_rows coll p _ names k j r hr _ (each_keeps_rows coll p _ names k j r hr _ h)))

/- ANY ORDER OF STEPS, CUT OFF ANYWHERE -/

theorem step_tidy (whose : Nat → Nat) (w v : World) (a : Action) (t : Tidy whose w) (f : a.fair whose) (h : w.step coll a = some v) : Tidy whose v := by
  simp only [World.step, Option.map_eq_some_iff] at h
  obtain ⟨c, _, rfl⟩ := h
  exact put_tidy coll w whose t _ _ c f

theorem step_other (w v : World) (a : Action) (h : w.step coll a = some v) (q j : Nat) (n : (q, j) ≠ a.who) :
    v.cell coll q j = w.cell coll q j := by
  simp only [World.step, Option.map_eq_some_iff] at h
  obtain ⟨c, _, rfl⟩ := h
  exact put_other coll w _ _ q j c (fun e => n (by rw [e.1, e.2]))

theorem step_self (whose : Nat → Nat) (w v : World) (a : Action) (t : Tidy whose w) (f : a.fair whose) (h : w.step coll a = some v) :
    act (w.cell coll a.who.1 a.who.2) a = some (v.cell coll a.who.1 a.who.2) := by
  simp only [World.step, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, rfl⟩ := h
  rw [put_self coll w whose t _ _ c f]; exact hc

theorem run_tidy (whose : Nat → Nat) (as : List Action) :
    ∀ w v : World, Tidy whose w → (∀ a ∈ as, a.fair whose) → w.run coll as = some v → Tidy whose v := by
  induction as with
  | nil => intro w v t _ h; simp [World.run] at h; rw [← h]; exact t
  | cons a as ih =>
    intro w v t f h
    simp only [World.run, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, hv⟩ := h
    exact ih u v (step_tidy coll whose w u a t (f a (List.mem_cons_self ..)) hu) (fun b hb => f b (List.mem_cons_of_mem _ hb)) hv

/-- One write changes what a person has only if that person saves or deletes that record. -/
theorem step_truth (whose : Nat → Nat) (w v : World) (a : Action) (t : Tidy whose w) (f : a.fair whose) (h : w.step coll a = some v)
    (p i : Nat) (n : ¬(a.isOwn = true ∧ a.who = (p, i))) : truth (v.cell coll p i) = truth (w.cell coll p i) := by
  by_cases e : a.who = (p, i)
  · have hs := step_self coll whose w v a t f h
    rw [e] at hs
    have ho : a.isOwn ≠ true := fun x => n ⟨x, e⟩
    cases a <;> simp [Action.isOwn] at ho
    all_goals first
      | exact act_repair_truth _ _ _ rfl hs
      | exact act_damage_truth _ _ _ _ _ hs
  · rw [step_other coll w v a h p i (fun x => e x.symm)]

/-- Nothing is lost or changed by repairs, damage, power cuts, or anybody else. -/
theorem kept_until_own_change (whose : Nat → Nat) (p i : Nat) (as : List Action) :
    ∀ w v : World, Tidy whose w → (∀ a ∈ as, a.fair whose) → (∀ a ∈ as, ¬(a.isOwn = true ∧ a.who = (p, i))) →
      w.run coll as = some v → truth (v.cell coll p i) = truth (w.cell coll p i) := by
  induction as with
  | nil => intro w v _ _ _ h; simp [World.run] at h; rw [h]
  | cons a as ih =>
    intro w v t f n h
    simp only [World.run, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, hv⟩ := h
    have fa := f a (List.mem_cons_self ..)
    rw [ih u v (step_tidy coll whose w u a t fa hu) (fun b hb => f b (List.mem_cons_of_mem _ hb)) (fun b hb => n b (List.mem_cons_of_mem _ hb)) hv]
    exact step_truth coll whose w u a t fa hu p i (n a (List.mem_cons_self ..))

/-- A deletion counts from the first write. -/
theorem delete_counts (whose : Nat → Nat) (w v : World) (p i : Nat) (t : Tidy whose w) (f : whose i = p) (h : w.step coll (.delete p i) = some v) :
    truth (v.cell coll p i) = none :=
  act_delete_truth _ _ _ _ (step_self coll whose w v (.delete p i) t f h)

/- RULE 3: a deleted memory never returns unless the person saves it again. -/
theorem deleted_never_returns (whose : Nat → Nat) (p i : Nat) (as : List Action) :
    ∀ w v : World, Tidy whose w → (∀ a ∈ as, a.fair whose) → (∀ a ∈ as, ¬(a.isSave = true ∧ a.who = (p, i))) →
      truth (w.cell coll p i) = none → w.run coll as = some v →
      truth (v.cell coll p i) = none ∧ (v.cell coll p i).main = none := by
  induction as with
  | nil =>
    intro w v _ _ _ g h
    simp [World.run] at h; subst h
    exact ⟨g, main_none_of_truth _ g⟩
  | cons a as ih =>
    intro w v t f n g h
    simp only [World.run, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, hv⟩ := h
    have fa := f a (List.mem_cons_self ..)
    refine ih u v (step_tidy coll whose w u a t fa hu) (fun b hb => f b (List.mem_cons_of_mem _ hb)) (fun b hb => n b (List.mem_cons_of_mem _ hb)) ?_ hv
    by_cases e : a.isOwn = true ∧ a.who = (p, i)
    · have hs := step_self coll whose w u a t fa hu
      have na := n a (List.mem_cons_self ..)
      rw [e.2] at hs
      cases a <;> simp_all [Action.isOwn, Action.isSave]
      · exact act_clear_none _ _ _ _ hs g
      · exact act_delete_truth _ _ _ _ hs
    · rw [step_truth coll whose w u a t fa hu p i e]; exact g

/-- A repair cut off after any of its writes, then done again, ends where one whole repair ends. -/
theorem cut_off_then_repaired (whose : Nat → Nat) (w v : World) (t : Tidy whose w) (p : Nat) (names : List Nat)
    (hn : ∀ i ∈ names, whose i = p) (as : List Action) (f : ∀ a ∈ as, a.fair whose) (r : ∀ a ∈ as, a.isRepair = true)
    (h : w.run coll as = some v) (j : Nat) (hj : j ∈ names) :
    (v.agree coll p names).cell coll p j = (w.agree coll p names).cell coll p j := by
  have tv := run_tidy coll whose as w v t f h
  have k := kept_until_own_change coll whose p j as w v t f (fun a ha x => by
    have := r a ha; cases a <;> simp_all [Action.isOwn, Action.isRepair]) h
  have a1 := copies_match coll whose v tv p names hn j hj
  have a2 := copies_match coll whose w t p names hn j hj
  have hm := a1.2.trans (k.trans a2.2.symm)
  obtain ⟨s1, g1⟩ := a1.1
  obtain ⟨s2, g2⟩ := a2.1
  generalize (v.agree coll p names).cell coll p j = x at *
  generalize (w.agree coll p names).cell coll p j = y at *
  obtain ⟨m, g, d⟩ := x
  obtain ⟨m', g', d'⟩ := y
  simp_all

/- THE ONE GAP IN R0232, recorded openly -/

/-- PostgreSQL is away and Chroma holds the only copy. The person saves the same words again. The old
    row goes first, and a power cut falls before the new one is written: the memory is gone. -/
theorem second_save_cut_off_can_lose_it :
    act ⟨none, false, some (7, true)⟩ (.clearAlone 1 1) = some ⟨none, false, none⟩ ∧
    truth ⟨none, false, some (7, true)⟩ = some 7 ∧ truth ⟨none, false, none⟩ = none := by decide

/-- Writing the new row over the old one in a single step closes it. -/
theorem single_step_closes_it (c : Cell) (v : Nat) : truth { c with dup := some (v, true) } ≠ none := by
  obtain ⟨m, g, d⟩ := c
  cases m <;> simp [truth]

end ALLIS.MemorySync
