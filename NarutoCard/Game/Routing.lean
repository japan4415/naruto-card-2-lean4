import NarutoCard.Game.CompleteAction

namespace NarutoCard

/-- Routing only. Passing this test says nothing about costs, targets
    or other card-specific preconditions. -/
def Input.routed (t : Turn) (c : Control) (i : Input) : Bool :=
  match c, i with
  | .won _, _ => false
  | _, .auto => (c.player t).isNone
  | .phase .main, .play p a => p == t.actor && match a with
    | .answer _ | .pass => false
    | _ => true
  | .window w, .play p .pass | .window w, .play p (.support _) => p == w.priority
  | .choose who _, .play p (.answer _) => p == who
  | _, .play .. => false

variable {cfg : Config} {s t : GameState} {i : Input}

theorem reject_unrouted (cfg : Config) (bad : i.routed s.turn s.control = false) :
    ∃ reason, Reject cfg s i reason := by
  simp only [reject_action_iff]
  cases i with
  | auto =>
    cases h : s.control
    case' phase phase => cases phase
    all_goals simp [Input.routed, h, Control.player] at bad
    all_goals simp [GameState.actions, h, Edit.automatic, Plan.deny, Plan.eval]
  | play p a =>
    by_cases actor : s.control.player s.turn = some p
    · cases h : s.control <;> simp [h, Control.player] at actor
      case phase phase =>
        cases phase <;> simp at actor
        cases a <;> simp [h, Input.routed, actor] at bad
        all_goals simp [GameState.actions, h, Edit.play, Plan.need, Control.player, actor,
          Bind.bind, Edit.mainAction, Plan.bind, Plan.deny, Plan.eval]
      all_goals
        cases a <;> simp [Input.routed, h, actor] at bad
        all_goals simp [GameState.actions, h, Edit.play, Plan.need, Control.player, actor,
          Bind.bind, Plan.bind, Plan.deny, Plan.eval]
    · simp only [GameState.actions]
      split
      · exact ⟨_, rfl⟩
      · contradiction
      · rename_i eq _
        cases eq
        simp [Edit.play, Plan.need, Bind.bind, Plan.bind, Plan.eval, actor]

theorem covered_unrouted (cfg : Config) (bad : i.routed s.turn s.control = false) :
    Covered cfg s i := by
  obtain ⟨_, denied⟩ := reject_unrouted cfg bad
  exact denied.covered

theorem Step.routed (st : Step cfg s i t) : i.routed s.turn s.control = true := by
  cases h : i.routed s.turn s.control
  · obtain ⟨_, denied⟩ := reject_unrouted cfg h
    exact False.elim (reject_excludes_step denied st)
  · rfl

end NarutoCard
