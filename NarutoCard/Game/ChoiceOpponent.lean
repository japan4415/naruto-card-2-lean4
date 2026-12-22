import NarutoCard.Game.ResolutionChoice
import NarutoCard.Game.MainChoice

namespace NarutoCard
variable {cfg : Config} {s u : GameState} {i : Input} {p : Seat} {r : Request}

private theorem choose_before {b : Board} {c : Control}
    (ok : (conclude cfg b c).eval = .ok (.choose p r)) : c = .choose p r := by
  have checked : (adjudicate cfg.edition b c).eval = .ok (.choose p r) → c = .choose p r := by
    unfold adjudicate
    split
    · intro bad; contradiction
    · split <;> intro h <;> cases h; rfl
  cases c <;> first | exact checked ok | cases ok <;> rfl

private theorem pass_ne_choice {w : Window} {rules : Rulings} :
    (w.pass rules).eval ≠ .ok (.choose p r) := by
  intro ok
  unfold Window.pass at ok
  split at ok
  · cases ok
  · obtain ⟨q, _, result⟩ := Plan.eval_bind_ok.mp ok
    have checked := q.next_checked
    rw [show q.next = .choose p r from Outcome.ok.inj result] at checked
    contradiction

private theorem play_choice {b : Board} {e f : Edit cfg b} {t : Turn} {who : Seat}
    {act : Action} {c : Control} (hb : Board.OK cfg b)
    (ok : (e.play t c who act).eval = .ok (f, .choose p r)) :
    c = .phase .main ∧ f.board p.other = e.board p.other := by
  obtain ⟨_, _, result⟩ := Plan.eval_bind_ok.mp ok
  dsimp only at result
  split at result
  · exact ⟨rfl, (Edit.main_choice hb result).2⟩
  · next q _ _ _ =>
    obtain ⟨_, _, eq⟩ := Plan.eval_bind_ok.mp result
    have checked := q.next_checked
    rw [(Prod.mk.inj (Outcome.ok.inj eq)).2] at checked
    contradiction
  · obtain ⟨_, _, eq⟩ := Plan.eval_bind_ok.mp result
    cases eq
  · obtain ⟨_, passed, eq⟩ := Plan.eval_bind_ok.mp result
    cases eq
    exact False.elim (pass_ne_choice passed)
  · obtain ⟨⟨_, _⟩, _, eq⟩ := Plan.eval_bind_ok.mp result
    cases eq
  · contradiction

theorem Step.choice_other (st : Step cfg s i u) (reach : Reachable cfg s)
    (phase : u.control = .choose p r) : defeated .demo u.board p.other = false := by
  obtain ⟨e, c, ok, board, _, done⟩ := st.action_result
  rw [phase] at done
  rw [choose_before done] at ok
  rw [board]
  cases i with
  | auto =>
    have action : ((Edit.begin cfg s.board).automatic s.turn s.control).eval =
        .ok (e, .choose p r) := by
      cases h : s.control <;> simp [GameState.actions, h, Plan.deny, Plan.eval] at ok <;> exact ok
    obtain ⟨checked, same, _⟩ := Edit.automatic_choice action
    exact same.trans ((reach.live checked).survives p.other)
  | play who act =>
    have action : ((Edit.begin cfg s.board).play s.turn s.control who act).eval =
        .ok (e, .choose p r) := by
      cases h : s.control <;> simp [GameState.actions, h, Plan.deny, Plan.eval] at ok <;> exact ok
    obtain ⟨main, same⟩ := play_choice (reachable_wf reach).1 action
    have before := (reach.live (by rw [main]; rfl)).survives p.other
    rw [defeated, exhausted, same]
    exact before

theorem Reachable.choice_other (reach : Reachable cfg s) (phase : s.control = .choose p r) :
    defeated .demo s.board p.other = false := by
  obtain ⟨setup, initial, inputs, start, path⟩ := reach
  have result := run_preserves (inv := fun v => Reachable cfg v ∧
      (v.control = .choose p r → defeated .demo v.board p.other = false))
    (fun ⟨prior, _⟩ st => ⟨prior.run (.cons st (.nil _)), st.choice_other prior⟩)
    path ⟨⟨setup, initial, [], start, .nil _⟩, by
      obtain ⟨_, _, _, _, initPhase, _⟩ := start
      simp [initPhase]⟩
  exact result.2 phase

end NarutoCard
