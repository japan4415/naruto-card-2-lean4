import NarutoCard.Game.Live
import NarutoCard.Game.Progress

namespace NarutoCard
variable {cfg : Config} {s t : GameState} {i : Input}

/-- Converse to Step.action_result. Neither the result of step nor
    coverage is a hypothesis. -/
theorem Step.of_action {e : Edit cfg s.board} {c d : Control}
    (action : (s.actions cfg i).eval = .ok (e, c))
    (finish : (conclude cfg e.board c).eval = .ok d)
    (valid : d.valid cfg s.afterTurn e.board = true) :
    Step cfg s i ⟨e.board, s.afterTurn, d⟩ := by
  apply step_sound
  simp [step, rules, Bind.bind, Plan.eval_bind, action, finish, valid, Pure.pure, Plan.eval]

theorem Step.of_live_action {e : Edit cfg s.board} {c : Control}
    (action : (s.actions cfg i).eval = .ok (e, c))
    (live : e.board.live) (valid : c.valid cfg s.afterTurn e.board = true) :
    Step cfg s i ⟨e.board, s.afterTurn, c⟩ :=
  Step.of_action action (live.conclude_eq cfg c) valid

/-- Adjudication can raise a question and validation can expose a model
    gap. Neither can turn a successful action into a player violation. -/
theorem reject_action_iff {reason : String} :
    Reject cfg s i reason ↔ (s.actions cfg i).eval = .illegal reason := by
  rw [reject_iff]
  simp only [step, rules, Bind.bind, Plan.eval_bind]
  cases h : (s.actions cfg i).eval with
  | ok pair =>
    obtain ⟨e, c⟩ := pair
    dsimp only
    have pre := conclude_premises cfg e.board c
    cases last : (conclude cfg e.board c).eval with
    | illegal msg => exact False.elim (pre.no_reject (Plan.eval_illegal.mp last))
    | ok d => by_cases h : d.valid cfg s.afterTurn e.board = true <;> simp [h, Plan.eval, Pure.pure]
    | _ => simp
  | _ => simp

theorem Plan.Covered.bind {α β : Type} {p : Plan α} {f : α → Plan β}
    (known : p.Covered) (after : ∀ a, p.eval = .ok a → (f a).Covered) :
    (p.bind f).Covered := by
  induction p with
  | give a => exact after a rfl
  | check P msg k ih =>
    intro hp
    apply ih hp (known hp)
    intro a success
    exact after a (by simp [Plan.eval, hp, success])
  | _ => contradiction

theorem Covered.of_live_actions (actions : (s.actions cfg i).Covered)
    (after : ∀ e c, (s.actions cfg i).eval = .ok (e, c) →
      e.board.live ∧ c.valid cfg s.afterTurn e.board = true) : Covered cfg s i := by
  rcases Plan.decides actions with ⟨⟨e, c⟩, ok⟩ | ⟨_, bad⟩
  · obtain ⟨live, valid⟩ := after e c ok
    exact (Step.of_live_action ok live valid).covered
  · exact (reject_action_iff.mpr bad).covered

end NarutoCard
