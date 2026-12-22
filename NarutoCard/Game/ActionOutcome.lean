import NarutoCard.Game.ActionCompletion

namespace NarutoCard
variable {cfg : Config} {s : GameState} {i : Input}

/-- The public result keeps the action's events and board, and
    reports exactly the control chosen by adjudication. -/
theorem Reachable.action_events (reach : Reachable cfg s)
    {e : Edit cfg s.board} {c : Control} (act : (s.actions cfg i).Allows (e, c)) :
    ∃ d, (conclude cfg e.board c).Allows d ∧
      stepWithEvents cfg s i = .ok (⟨e.board, s.afterTurn, d⟩, e.events) := by
  obtain ⟨d, finish, valid, _⟩ := reach.complete_action act
  refine ⟨d, finish, ?_⟩
  simp [stepWithEvents, rules, Bind.bind, Plan.eval_bind, Plan.eval_ok.mpr act,
    Plan.eval_ok.mpr finish, valid, Pure.pure, Plan.eval]

/-- On reachable states the action itself accounts for every gap
    including its exact reason. -/
theorem Reachable.action_gaps (reach : Reachable cfg s) (i : Input) (msg : String) :
    (step cfg s i = .unresolved msg ↔ (s.actions cfg i).eval = .unresolved msg) ∧
    (step cfg s i = .unsupported msg ↔ (s.actions cfg i).eval = .unsupported msg) := by
  cases act : (s.actions cfg i).eval with
  | ok pair =>
    obtain ⟨e, c⟩ := pair
    obtain ⟨_, _, _, st⟩ := reach.complete_action (Plan.eval_ok.mp act)
    simp [step_complete st]
  | _ => simp [step, rules, Bind.bind, Plan.eval_bind, act]

end NarutoCard
