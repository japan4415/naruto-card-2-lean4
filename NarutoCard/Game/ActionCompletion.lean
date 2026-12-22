import NarutoCard.Game.AutomaticAdjudication
import NarutoCard.Game.PlayerAdjudication

namespace NarutoCard
variable {cfg : Config} {s : GameState} {i : Input}

theorem Reachable.actions_covered_iff (reach : Reachable cfg s) (i : Input) :
    (s.actions cfg i).Covered ↔ Covered cfg s i := by
  refine ⟨?_, fun h => Plan.Covered.left h⟩
  cases i
  · exact reach.covered_of_automatic
  · exact reach.covered_of_player

/-- A locally allowed action always reaches a valid control point.
    No extra hypothesis on the adjudication or validation result is needed. -/
theorem Reachable.complete_action (reach : Reachable cfg s)
    {e : Edit cfg s.board} {c : Control} (act : (s.actions cfg i).Allows (e, c)) :
    ∃ d, (conclude cfg e.board c).Allows d ∧ d.valid cfg s.afterTurn e.board = true ∧
      Step cfg s i ⟨e.board, s.afterTurn, d⟩ := by
  have covered := (reach.actions_covered_iff i).mp act.covered
  have ok := Plan.eval_ok.mpr act
  obtain ⟨t, st⟩ := (covered_iff.mp covered).resolve_right (by
    rintro ⟨msg, bad⟩
    have illegal := reject_action_iff.mp bad
    rw [ok] at illegal
    contradiction)
  obtain ⟨f, ctrl, result, board, turn, finish⟩ := st.action_result
  cases Outcome.ok.inj (ok.symm.trans result)
  have valid := (step_preserves (reachable_wf reach) st).2
  rw [board, turn] at valid
  exact ⟨t.control, Plan.eval_ok.mp finish, valid, Step.of_action ok finish valid⟩

theorem Reachable.action_step_iff (reach : Reachable cfg s) (i : Input) :
    (∃ t, Step cfg s i t) ↔ ∃ e c, (s.actions cfg i).Allows (e, c) := by
  constructor
  · rintro ⟨_, st⟩
    obtain ⟨e, c, ok, _⟩ := st.action_result
    exact ⟨e, c, Plan.eval_ok.mp ok⟩
  · rintro ⟨_, _, act⟩
    obtain ⟨_, _, _, st⟩ := reach.complete_action act
    exact ⟨_, st⟩

end NarutoCard
