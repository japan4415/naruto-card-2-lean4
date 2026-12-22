import NarutoCard.Game.Step

namespace NarutoCard
variable {cfg : Config} {s t : GameState} {i : Input}

/-- Every transition completes a single action and adjudicates its result.
    In particular, a cut-in cannot change whose turn it is. -/
theorem Step.action_result (st : Step cfg s i t) :
    ∃ e c, (s.actions cfg i).eval = .ok (e, c) ∧ t.board = e.board ∧
      t.turn = s.afterTurn ∧ (conclude cfg e.board c).eval = .ok t.control := by
  cases st with
  | rule u ok =>
    have action := Plan.eval_ok.mpr ok
    simp only [rules, Bind.bind, Plan.eval_bind, Pure.pure] at action
    split at action <;> try contradiction
    next pair first =>
      cases pair with
      | mk e c =>
        split at action <;> try contradiction
        next ctrl last =>
          split at action <;> try contradiction
          cases action
          exact ⟨e, c, first, rfl, rfl, last⟩

theorem Step.turn (st : Step cfg s i t) :
    t.turn = if s.control = .phase .endTurn then s.turn.next else s.turn := by
  obtain ⟨_, _, _, _, turn, _⟩ := st.action_result
  rw [turn]
  unfold GameState.afterTurn
  cases s.control <;> try rfl
  next p => cases p <;> rfl

theorem Step.player {p : Seat} {a : Action} (st : Step cfg s (.play p a) t) :
    s.control.player s.turn = some p := by
  obtain ⟨_, _, result, _⟩ := st.action_result
  simp only [GameState.actions] at result
  split at result <;> try contradiction
  · rename_i eq _
    cases eq
    simp only [Edit.play, Plan.need, Bind.bind, Plan.bind, Plan.eval] at result
    split at result <;> first | assumption | contradiction

theorem Step.automatic (st : Step cfg s .auto t) : s.control.player s.turn = none := by
  obtain ⟨_, _, result, _⟩ := st.action_result
  cases h : s.control with
  | phase phase =>
    cases phase <;> first | rfl | simp [GameState.actions, h, Edit.automatic, Plan.deny, Plan.eval] at result
  | _ => first | rfl | simp [GameState.actions, h, Edit.automatic, Plan.deny, Plan.eval] at result

end NarutoCard
