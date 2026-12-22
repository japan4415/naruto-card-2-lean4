module

public import NarutoCard.Game.Actions

@[expose] public section

namespace NarutoCard

structure Transition (cfg : Config) (s : GameState) where
  state : GameState
  keep : WellFormed cfg s → WellFormed cfg state
  events : List Event

/-- Apply victory rules at completed boundaries. The only draw inside a
    pending effect checks its own timing hypothesis in Edit.cycle. -/
def conclude (cfg : Config) (b : Board) (c : Control) : Plan Control :=
  match c with
  | .choose .. | .won _ => .give c
  | _ => adjudicate cfg.edition b c

def rules (cfg : Config) (s : GameState) (i : Input) : Plan (Transition cfg s) := do
  let (e, pending) ← s.actions cfg i
  let ctrl ← conclude cfg e.board pending
  if valid : ctrl.valid cfg s.afterTurn e.board = true then
    return ⟨⟨e.board, s.afterTurn, ctrl⟩, (fun h => ⟨e.keep h.1, valid⟩), e.events⟩
  else return ← .missing "inconsistent control"

inductive Step (cfg : Config) (s : GameState) (i : Input) : GameState → Prop where
  | rule (u : Transition cfg s) : (rules cfg s i).Allows u → Step cfg s i u.state

def Covered (cfg : Config) (s : GameState) (i : Input) := (rules cfg s i).Covered
def Reject (cfg : Config) (s : GameState) (i : Input) (r : String) :=
  (rules cfg s i).Rejects r

def step (cfg : Config) (s : GameState) (i : Input) : Outcome GameState :=
  match (rules cfg s i).eval with
  | .ok u => .ok u.state
  | .illegal r => .illegal r
  | .unresolved q => .unresolved q
  | .unsupported m => .unsupported m

def stepWithEvents (cfg : Config) (s : GameState) (i : Input) :
    Outcome (GameState × List Event) :=
  match (rules cfg s i).eval with
  | .ok u => .ok (u.state, u.events)
  | .illegal r => .illegal r
  | .unresolved q => .unresolved q
  | .unsupported m => .unsupported m

variable {cfg : Config} {s t : GameState} {i : Input} {r : String}

theorem stepWithEvents_forget :
    (match stepWithEvents cfg s i with
    | .ok (u, _) => Outcome.ok u
    | .illegal msg => .illegal msg
    | .unresolved q => .unresolved q
    | .unsupported m => .unsupported m) = step cfg s i := by
  unfold step stepWithEvents
  cases (rules cfg s i).eval <;> rfl

theorem stepWithEvents_spec :
    step cfg s i = .ok t ↔ ∃ es, stepWithEvents cfg s i = .ok (t, es) := by
  unfold step stepWithEvents
  cases (rules cfg s i).eval <;> simp

theorem step_preserves (h : WellFormed cfg s) (st : Step cfg s i t) : WellFormed cfg t := by
  cases st with | rule u _ => exact u.keep h

theorem step_sound (h : step cfg s i = .ok t) : Step cfg s i t := by
  unfold step at h
  split at h <;> try contradiction
  next u he => cases h; exact .rule u (Plan.eval_ok.mp he)

theorem step_complete (h : Step cfg s i t) : step cfg s i = .ok t := by
  cases h with
  | rule _ allowed => rw [step, Plan.eval_ok.mpr allowed]

theorem Step.covered (h : Step cfg s i t) : Covered cfg s i := by
  cases h with | rule _ ok => exact ok.covered

theorem covered_decides (h : Covered cfg s i) :
    (∃ u, step cfg s i = .ok u) ∨ (∃ msg, step cfg s i = .illegal msg) := by
  rcases Plan.decides h with ⟨u, ok⟩ | ⟨msg, bad⟩
  · exact .inl ⟨u.state, by rw [step, ok]⟩
  · exact .inr ⟨msg, by rw [step, bad]⟩

theorem illegal_sound (h : step cfg s i = .illegal r) : Reject cfg s i r := by
  unfold step at h
  split at h <;> try contradiction
  next _ he => cases h; exact Plan.eval_illegal.mp he

theorem reject_excludes_step (bad : Reject cfg s i r) : ¬Step cfg s i t := by
  intro st
  have ok := step_complete st
  rw [step, Plan.eval_illegal.mpr bad] at ok
  contradiction

theorem terminal_illegal {winner : Seat} (over : s.control = .won winner) (input : Input) :
    step cfg s input = .illegal "game over" := by
  simp [step, rules, GameState.actions, over, Plan.deny, Bind.bind, Plan.bind, Plan.eval]

theorem terminal_stops {winner : Seat} (over : s.control = .won winner) : ¬Step cfg s i t :=
  reject_excludes_step (illegal_sound (terminal_illegal over i))

theorem Step.deterministic {u : GameState} (a : Step cfg s i t) (b : Step cfg s i u) :
    t = u := Outcome.ok.inj ((step_complete a).symm.trans (step_complete b))

end NarutoCard
