import NarutoCard.Game.AnswerOpponent

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board} {e f : Edit cfg b} {p : Seat} {t : Turn}
    {c x y : CardId} {ctrl : Control}

theorem sacrifice_other {n : Nat} (ok : (e.sacrifice p x y n).eval = .ok f) :
    f.board p.other = e.board p.other := by
  simp only [sacrifice, Plan.eval_bind_ok, Bind.bind, Pure.pure] at ok
  obtain ⟨_, _, _, _, rest⟩ := ok
  split at rest <;> simp only [Plan.eval_bind_ok, Plan.eval, Outcome.ok.injEq] at rest
  case' isTrue => obtain ⟨_, _, _, _, _, _, rest⟩ := rest
  all_goals
    obtain ⟨_, left, _, right, rfl⟩ := rest
    exact (move_other right).trans (move_other left)

theorem playEX_other (hb : Board.OK cfg b) (ok : (e.playEX t c x y).eval = .ok (f, ctrl)) :
    f.board t.actor.other = e.board t.actor.other ∧
    ctrl.valid cfg t f.board = true ∧ ∃ r, ctrl = .choose t.actor r := by
  simp only [playEX, Plan.eval_bind_ok, Bind.bind, Plan.eval, Pure.pure,
    Outcome.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨valid, _, _, _, req, _, _, sacrifice, _, entered, rfl, rfl⟩ := ok
  have owner := (enter_effect entered).1
  have mem := (e.keep hb t.actor).registered valid.down.2
  refine ⟨(enter_effect entered).2.1.trans (sacrifice_other sacrifice), ?_, _, rfl⟩
  cases req.onEntry <;>
    simp [Control.valid, Control.aligned, Control.ids, Control.activations, owner, mem]

theorem playSingle_other (ok : (e.playSingle t c x).eval = .ok (f, ctrl)) :
    f.board t.actor.other = e.board t.actor.other ∧
    ctrl.valid cfg t f.board = true ∧ (∀ who r, ctrl = .choose who r → who = t.actor) := by
  simp only [playSingle, singleEntry, Plan.eval_bind_ok, Bind.bind, Pure.pure] at ok
  obtain ⟨_, _, _, _, ⟨n, effect⟩, _, _, _, rest⟩ := ok
  split at rest <;> simp only [Plan.eval_bind_ok] at rest
  case' isTrue => obtain ⟨_, _, _, _, rest⟩ := rest
  all_goals
    obtain ⟨_, moved, g, entered, last⟩ := rest
    have before := move_other moved
    have other : g.board t.actor.other = e.board t.actor.other :=
      (enter_effect entered).2.1.trans before
    cases effect <;> simp only [Plan.eval_bind_ok, Plan.eval, Outcome.ok.injEq, Prod.mk.injEq] at last
    · obtain ⟨rfl, rfl⟩ := last
      exact ⟨other, by simp [Control.valid, Control.aligned, Control.ids, Control.activations],
        by simp⟩
    · obtain ⟨⟨h, top⟩, reveal, after⟩ := last
      have same := (reveal_other reveal).trans other
      split at after
      · cases after; exact ⟨same, rfl, by simp⟩
      · obtain ⟨u, deployed, finish⟩ := Plan.eval_bind_ok.mp after
        have result := (enter_effect deployed).2.1.trans same
        have entry : (u.onEntry t.actor top).valid cfg t u.board = true ∧
            ∀ who r, u.onEntry t.actor top = .choose who r → who = t.actor := by
          unfold onEntry
          split <;> simp [Control.valid, Control.aligned, Control.ids, Control.activations]
        split at finish
        · obtain ⟨_, _, endStep⟩ := Plan.eval_bind_ok.mp finish
          split at endStep <;> cases endStep
          · exact ⟨result, rfl, by simp⟩
          · exact ⟨result, entry⟩
        · cases finish; exact ⟨result, entry⟩

end NarutoCard.Edit
