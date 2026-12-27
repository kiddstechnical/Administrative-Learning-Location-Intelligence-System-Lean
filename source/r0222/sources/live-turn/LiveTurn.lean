/-
ALLIS live release: how one question is answered.

A model of the rules in `allis_model_lanes.py`, `request_observation.py` and
`ordinary_collective_runtime.py`, written after the release was built. It proves
that the rules, as stated here, have the listed properties. It does not prove
that the Python programs follow them. It uses no library beyond Lean itself.
-/
namespace ALLIS.LiveTurn

/-! ## Two lanes -/

inductive Lane | card | processor
  deriving DecidableEq

/-- One model at a time on the graphics card, two on the processor. -/
def slots : Lane → Nat
  | .card => 1
  | .processor => 2

structure Busy where
  card : Nat
  processor : Nat

def Busy.at (b : Busy) : Lane → Nat
  | .card => b.card
  | .processor => b.processor

inductive Step | take (l : Lane) | giveBack (l : Lane)

/-- A lane is taken only when it has a free slot. Otherwise nothing changes. -/
def step (b : Busy) : Step → Busy
  | .take .card => if b.card < slots .card then { b with card := b.card + 1 } else b
  | .take .processor => if b.processor < slots .processor then { b with processor := b.processor + 1 } else b
  | .giveBack .card => { b with card := b.card - 1 }
  | .giveBack .processor => { b with processor := b.processor - 1 }

def Within (b : Busy) : Prop := b.card ≤ slots .card ∧ b.processor ≤ slots .processor

theorem step_within (b : Busy) (s : Step) (h : Within b) : Within (step b s) := by
  obtain ⟨h1, h2⟩ := h
  cases s with
  | take l => cases l <;> simp only [step] <;> split <;> simp_all [Within, slots] <;> omega
  | giveBack l => cases l <;> simp_all [step, Within, slots] <;> omega

/-- Whatever the order of events, no lane ever holds more models than its slots. -/
theorem lanes_never_overfull (events : List Step) :
    Within (events.foldl step ⟨0, 0⟩) := by
  suffices h : ∀ b, Within b → Within (events.foldl step b) from h _ (by simp [Within])
  induction events with
  | nil => intro b h; exact h
  | cons s rest ih => intro b h; exact ih _ (step_within b s h)

theorem at_most_one_model_on_the_card (events : List Step) :
    (events.foldl step ⟨0, 0⟩).card ≤ 1 := (lanes_never_overfull events).1

theorem at_most_two_models_on_the_processor (events : List Step) :
    (events.foldl step ⟨0, 0⟩).processor ≤ 2 := (lanes_never_overfull events).2

/-! ## Permission is checked before a model is asked and before its answer is used -/

structure Call where
  allowedBefore : Bool
  allowedAfter : Bool
  finished : Bool

def asked (c : Call) : Bool := c.allowedBefore

def usedAnswer (c : Call) (text : String) : Option String :=
  if c.allowedBefore && c.finished && c.allowedAfter then some text else none

theorem never_asked_without_permission (c : Call) (h : c.allowedBefore = false) :
    asked c = false := h

theorem used_answer_was_permitted_twice (c : Call) (t u : String) (h : usedAnswer c t = some u) :
    c.allowedBefore = true ∧ c.finished = true ∧ c.allowedAfter = true ∧ u = t := by
  unfold usedAnswer at h
  split at h
  · simp_all
  · simp at h

theorem permission_lost_means_no_answer (c : Call) (t : String) (h : c.allowedAfter = false) :
    usedAnswer c t = none := by simp [usedAnswer, h]

/-! ## All 21 answers reach the final writer -/

def allPresent (answers : List String) : Bool :=
  decide (answers.length = 21) && answers.all (fun a => decide (a ≠ ""))

/-- The final writer is given text only when 21 non-empty answers are there. -/
def forWriter (answers : List String) : Option (List String) :=
  if allPresent answers then some answers else none

theorem writer_receives_all_21 (answers given : List String) (h : forWriter answers = some given) :
    given.length = 21 ∧ (∀ a ∈ given, a ≠ "") ∧ given = answers := by
  unfold forWriter at h
  split at h
  · rename_i hp
    simp only [Option.some.injEq] at h
    subst h
    simp only [allPresent, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
    exact ⟨hp.1, hp.2, rfl⟩
  · simp at h

theorem missing_model_means_no_final_answer (answers : List String) (h : answers.length ≠ 21) :
    forWriter answers = none := by simp [forWriter, allPresent, h]

/-! ## The waiting line -/

structure Question where
  owner : Nat
  number : Nat
  deriving DecidableEq

/-- Up to twelve questions wait or run. The next one is turned away, not lost in the line. -/
def lineSize : Nat := 12

def join (line : List Question) (q : Question) : List Question × Bool :=
  if line.length < lineSize then (line ++ [q], true) else (line, false)

theorem line_never_too_long (line : List Question) (q : Question) (h : line.length ≤ lineSize) :
    (join line q).1.length ≤ lineSize := by
  unfold join; split <;> simp_all <;> omega

/-- Joining never moves anyone who was already waiting. -/
theorem joining_keeps_the_order (line : List Question) (q : Question) :
    line <+: (join line q).1 := by
  unfold join; split
  · exact List.prefix_append _ _
  · exact List.prefix_refl _

theorem first_in_line_stays_first (first : Question) (rest : List Question) (q : Question) :
    (join (first :: rest) q).1.head? = some first := by
  unfold join; split <;> simp

/-- A person may look only at their own question. -/
def look (reader : Nat) (q : Question) (answer : String) : Option String :=
  if reader = q.owner then some answer else none

theorem only_the_owner_sees_the_answer (reader : Nat) (q : Question) (a : String)
    (h : look reader q a ≠ none) : reader = q.owner := by
  unfold look at h; split at h
  · assumption
  · exact absurd rfl h

/-! ## An unfinished answer holds everything -/

inductive State | open | held
  deriving DecidableEq

inductive Event | finished | unfinished
  deriving DecidableEq

def after (s : State) (e : Event) : State :=
  match s, e with
  | .held, _ => .held
  | .open, .finished => .open
  | .open, .unfinished => .held

theorem hold_is_kept (events : List Event) : events.foldl after .held = .held := by
  induction events with
  | nil => rfl
  | cons e rest ih => simpa [after] using ih

theorem an_unfinished_answer_holds (before later : List Event) :
    (before ++ Event.unfinished :: later).foldl after .open = .held := by
  rw [List.foldl_append, List.foldl_cons]
  have h : after (before.foldl after .open) .unfinished = .held := by
    cases before.foldl after .open <;> rfl
  rw [h]; exact hold_is_kept later

end ALLIS.LiveTurn
