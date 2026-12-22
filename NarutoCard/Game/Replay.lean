module

public import NarutoCard.Core.Run
public import NarutoCard.Rules.Init
public import NarutoCard.Game.Step

@[expose] public section

namespace NarutoCard

def Exec (cfg : Config) (s : GameState) (i : Input) (t : GameState) :=
  step cfg s i = .ok t

def replay (cfg : Config) (s : GameState) : List Input → Outcome GameState
  | [] => .ok s
  | i :: is =>
    match step cfg s i with
    | .ok t => replay cfg t is
    | .illegal r => .illegal r
    | .unresolved q => .unresolved q
    | .unsupported f => .unsupported f

/-- An in-memory record freezes the edition, catalog revision, roster,
    ruling assumptions, opening orders, decisions and all automatic steps. -/
structure Record where
  config : Config
  setup : Setup
  inputs : List Input

def Record.run (r : Record) : Outcome GameState :=
  match init r.config r.setup with
  | .ok s => replay r.config s r.inputs
  | .illegal reason => .illegal reason
  | .unresolved q => .unresolved q
  | .unsupported f => .unsupported f

variable {cfg : Config} {s u : GameState} {is : List Input}

theorem run_iff : Run (Exec cfg) s is u ↔ Run (Step cfg) s is u := by
  constructor
  · intro path
    induction path with
    | nil => exact .nil _
    | cons h _ ih => exact .cons (step_sound h) ih
  · intro path
    induction path with
    | nil => exact .nil _
    | cons h _ ih => exact .cons (step_complete h) ih

theorem replay_spec : replay cfg s is = .ok u ↔ Run (Step cfg) s is u := by
  constructor
  · induction is generalizing s with
    | nil => intro h; cases h; exact .nil _
    | cons i is ih =>
      rw [replay]
      split
      · next t h => exact fun rest => .cons (step_sound h) (ih rest)
      all_goals simp
  · intro path
    induction path with
    | nil => rfl
    | cons h _ ih => rw [replay, step_complete h]; exact ih

def Reachable (cfg : Config) (u : GameState) :=
  ∃ setup s is, Init cfg setup s ∧ Run (Step cfg) s is u

theorem Reachable.run (h : Reachable cfg s) (steps : Run (Step cfg) s is u) :
    Reachable cfg u := by
  obtain ⟨setup, start, inputs, init, path⟩ := h
  exact ⟨setup, start, inputs ++ is, init, path.append steps⟩

theorem reachable_wf (h : Reachable cfg u) : WellFormed cfg u := by
  obtain ⟨_, _, _, start, path⟩ := h
  exact run_preserves (inv := WellFormed cfg) (fun wf st => step_preserves wf st)
    path (init_wf (init_spec.mpr start))

theorem record_spec {r : Record} : r.run = .ok u ↔
    ∃ s, Init r.config r.setup s ∧ Run (Step r.config) s r.inputs u := by
  constructor
  · unfold Record.run
    split
    · next s h => exact fun done => ⟨s, init_spec.mp h, replay_spec.mp done⟩
    all_goals simp
  · rintro ⟨s, start, path⟩
    rw [Record.run, init_spec.mpr start]
    exact replay_spec.mpr path

theorem Record.reachable {r : Record} (h : r.run = .ok u) : Reachable r.config u := by
  obtain ⟨s, start, path⟩ := record_spec.mp h
  exact ⟨_, s, _, start, path⟩

theorem record_wf {r : Record} (h : r.run = .ok u) : WellFormed r.config u :=
  reachable_wf (Record.reachable h)

/-- Each input of this particular record is covered at the state
    reached by its own prefix, including automatic steps. -/
def Record.CoveredInputs (r : Record) : Prop :=
  ∀ xs i ys, r.inputs = xs ++ i :: ys →
    ∃ a t, ({ r with inputs := xs } : Record).run = .ok a ∧
      Reachable r.config a ∧ Covered r.config a i ∧ Step r.config a i t ∧
      WellFormed r.config t

theorem Record.covered_inputs {r : Record} {u : GameState} (ok : r.run = .ok u) :
    r.CoveredInputs := by
  intro xs i ys eq
  obtain ⟨start, init, path⟩ := record_spec.mp ok
  rw [eq] at path
  obtain ⟨a, t, before, st, _⟩ := path.atInput
  have reach : Reachable r.config a := ⟨r.setup, start, xs, init, before⟩
  exact ⟨a, t, record_spec.mpr ⟨start, init, before⟩, reach, st.covered, st,
    step_preserves (reachable_wf reach) st⟩

end NarutoCard
