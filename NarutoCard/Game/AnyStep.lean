import NarutoCard.Game.StrategyCriteria

namespace NarutoCard
variable {cfg : Config} {s : GameState} {w : Window}

theorem Reachable.window_step_iff (reach : Reachable cfg s) (phase : s.control = .window w)
    (r : Reply) :
    (∃ u, Step cfg s (.play w.priority (.support r)) u) ↔
    ∃ f v, (Edit.begin cfg s.board).Response s.turn w r f v := by
  have act := window_response_action cfg phase r
  constructor
  · rintro ⟨_, st⟩
    obtain ⟨_, _, result, _⟩ := st.action_result
    rw [act, Plan.eval_bind_ok] at result
    obtain ⟨⟨f, v⟩, ok, _⟩ := result
    exact ⟨f, v, Edit.responded ok⟩
  · rintro ⟨f, v, response⟩
    have ok := Edit.respond_iff.mpr response
    have localKnown := (Plan.eval_ok.mp ok).covered
    have info := (Edit.respond_covered_iff (reachable_wf reach).1 reach.demo _ _ _ _).mp localKnown
    have known := (reach.window_support_iff phase r).mpr info
    rcases covered_iff.mp known with st | ⟨_, denied⟩
    · exact st
    · have bad := reject_action_iff.mp denied
      rw [act, Plan.eval_bind, ok] at bad
      contradiction

/-- If a second pass would require an unknown resolution order, a
    player might still be able to add a support instead. -/
def AlternativeReply (cfg : Config) (s : GameState) : Prop :=
  ∃ w r f v, s.control = .window w ∧
    (Edit.begin cfg s.board).Response s.turn w r f v

theorem Reachable.any_step_iff (reach : Reachable cfg s) :
    (∃ i u, Step cfg s i u) ↔ StrategyReady cfg s ∨ AlternativeReply cfg s := by
  constructor
  · rintro ⟨i, u, st⟩
    have goes := reach.strategy_iff
    have routed := st.routed
    cases phase : s.control with
    | won p => exact False.elim (terminal_stops phase st)
    | choose p r =>
      left
      exact goes.mp ((reach.choice_step_iff phase).mpr
        ((reach.any_choice_step_iff phase).mp ⟨i, u, st⟩))
    | window w =>
      cases i with
      | auto => simp [Input.routed, phase, Control.player] at routed
      | play who act =>
        cases act <;> simp [Input.routed, phase] at routed <;> subst who
        case pass =>
          exact Or.inl (goes.mp ⟨u, by simpa [fallback, phase] using st⟩)
        case support r =>
          obtain ⟨f, v, reply⟩ := (reach.window_step_iff phase r).mp ⟨u, st⟩
          exact Or.inr ⟨w, r, f, v, phase, reply⟩
    | phase p =>
      cases p
      case main => exact Or.inl (goes.mp ⟨_, by simpa [fallback, phase] using reach.end_main phase⟩)
      all_goals
        cases i with
        | auto => exact Or.inl (goes.mp ⟨u, by simpa [fallback, phase] using st⟩)
        | play who act => have := st.player; simp [phase, Control.player] at this
    | _ =>
      cases i with
      | auto => exact Or.inl (goes.mp ⟨u, by simpa [fallback, phase] using st⟩)
      | play who act => have := st.player; simp [phase, Control.player] at this
  · rintro (ready | ⟨w, r, f, v, phase, response⟩)
    · exact ⟨_, reach.strategy_iff.mpr ready⟩
    · exact ⟨_, (reach.window_step_iff phase r).mpr ⟨f, v, response⟩⟩

end NarutoCard
