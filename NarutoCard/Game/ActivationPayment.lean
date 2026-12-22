import NarutoCard.Game.AnswerOpponent
import NarutoCard.Game.Payment

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board} {e f : Edit cfg b} {t : Turn}
    {id : EffectId} {cost : List CardId} {target : Option CardId} {ctrl : Control}

theorem activate_payment {effect : MainEffect}
    (ok : (e.activate t id cost).eval = .ok (f, effect)) :
    ∃ a paid, (cfg.card (cfg.roster t.actor).leader).bind CardDef.main = some a ∧
      id = a.id ∧ effect = a.effect ∧ (e.pay t.actor a.cost cost).eval = .ok paid ∧
      f = paid.status (cfg.roster t.actor).leader (fun u => { u with used := id :: u.used }) := by
  simp only [activate, Bind.bind, Pure.pure, Plan.eval_bind_ok] at ok
  obtain ⟨a, printed, valid, _, rest⟩ := ok
  have text : (cfg.card (cfg.roster t.actor).leader).bind CardDef.main = some a := by
    unfold Plan.printed at printed
    split at printed <;> cases printed; assumption
  split at rest
  case' isTrue =>
    cases freq : a.frequency <;> rw [freq] at rest
    case once => contradiction
    case' unmarked =>
      obtain ⟨_, _, rest⟩ := Plan.eval_bind_ok.mp rest
      obtain ⟨_, _, rest⟩ := Plan.eval_bind_ok.mp rest
  all_goals
    obtain ⟨paid, pay, eq⟩ := Plan.eval_bind_ok.mp rest
    cases eq
    exact ⟨a, paid, text, valid.down, rfl, pay, rfl⟩

theorem activate_sides {effect : MainEffect} (hb : Board.OK cfg b)
    (ok : (e.activate t id cost).eval = .ok (f, effect)) :
    f.board t.actor.other = e.board t.actor.other ∧
    (f.board t.actor).zones = (e.board t.actor).zones ∧
    (f.read (cfg.roster t.actor).leader).used =
      id :: (e.read (cfg.roster t.actor).leader).used := by
  obtain ⟨_, paid, _, _, _, payment, rfl⟩ := activate_payment ok
  obtain ⟨_, zones, same, _, other⟩ := pay_spec.mp payment
  have own := (e.keep hb t.actor).1.2.1 (cfg.roster t.actor).leader (by simp [Roster.all])
  have ne : t.actor.other ≠ t.actor := by cases t.actor <;> decide
  simp [status, info, read, Board.set, own, ne, zones, same, other _ ne, Info.modify]

end NarutoCard.Edit
