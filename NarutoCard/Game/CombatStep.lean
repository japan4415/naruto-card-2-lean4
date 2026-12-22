import NarutoCard.Game.Step
import NarutoCard.Rules.CombatProof

namespace NarutoCard
variable {cfg : Config} {s t : GameState} {a : Attack}

theorem Step.combat_result (st : Step cfg s .auto t) (phase : s.control = .combat a) :
    ∃ f, ((Edit.begin cfg s.board).resolve a).eval = .ok f ∧ t.board = f.board := by
  cases st with
  | rule u ok =>
    have action := Plan.eval_ok.mpr ok
    simp only [rules, GameState.actions, phase, Edit.automatic, Bind.bind, Plan.eval_bind,
      Pure.pure, Plan.eval] at action
    split at action <;> try contradiction
    next f success =>
      split at action <;> try contradiction
      split at action <;> try contradiction
      cases action
      split at success <;> try contradiction
      cases success
      exact ⟨_, by assumption, rfl⟩

theorem Step.combat_no_counter (st : Step cfg s .auto t) (wf : WellFormed cfg s)
    (phase : s.control = .combat a) : t.board s.turn.actor = s.board s.turn.actor := by
  have sides := (Control.valid_spec.mp wf.2).1
  simp [phase, Control.aligned, Attack.aligned] at sides
  obtain ⟨f, ok, board⟩ := st.combat_result phase
  have ne : a.source.id.owner ≠ a.target.id.owner := by
    rw [sides.1, sides.2]
    cases s.turn.actor <;> decide
  rw [board, ← sides.1]
  exact Edit.resolve_no_counter ne ok

theorem Step.stopped_board (st : Step cfg s .auto t) (phase : s.control = .combat a)
    (cancelled : a.stopped = true) : t.board = s.board := by
  obtain ⟨f, ok, board⟩ := st.combat_result phase
  simp [Edit.resolve, cancelled, Pure.pure, Plan.eval] at ok
  rw [board, ← ok]
  rfl

end NarutoCard
