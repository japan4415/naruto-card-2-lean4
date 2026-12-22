import NarutoCard.Game.DrawCoverage
import NarutoCard.Rules.Deployment
import NarutoCard.Rules.Recovery

namespace NarutoCard
variable {cfg : Config} {s : GameState}

theorem Reachable.main_covered (reach : Reachable cfg s) (phase : s.control = .phase .main)
    (p : Seat) (a : Action)
    (known : ((Edit.begin cfg s.board).mainAction s.turn a).Covered)
    (after : ∀ e c, ((Edit.begin cfg s.board).mainAction s.turn a).eval = .ok (e, c) →
      e.board s.turn.actor.other = s.board s.turn.actor.other ∧
      c.valid cfg s.turn e.board = true) :
    Covered cfg s (.play p a) := by
  by_cases actor : p = s.turn.actor
  · subst p
    have reduce : (s.actions cfg (.play s.turn.actor a)).eval =
        ((Edit.begin cfg s.board).mainAction s.turn a).eval := by
      simp [GameState.actions, phase, Edit.play, Control.player, Plan.need, Bind.bind,
        Plan.bind, Plan.eval]
    rcases Plan.decides known with ⟨⟨e, c⟩, ok⟩ | ⟨_, bad⟩
    · obtain ⟨other, valid⟩ := after e c ok
      apply covered_with_survivor (p := s.turn.actor.other) reach.demo (reduce.trans ok)
      · have alive := (reach.live (by rw [phase]; rfl)).survives s.turn.actor.other
        simpa [defeated, exhausted, other] using alive
      · simpa [GameState.afterTurn, phase, Phase.advance] using valid
    · exact (reject_action_iff.mpr (reduce.trans bad)).covered
  · exact covered_unrouted cfg (by simp [Input.routed, phase, actor])

theorem Reachable.summon_covered (reach : Reachable cfg s) (phase : s.control = .phase .main)
    (p : Seat) (c : CardId) : Covered cfg s (.play p (.summon c)) := by
  apply reach.main_covered phase
  · simp [Edit.mainAction, Edit.summon, Edit.enter, Edit.move, Plan.need, Bind.bind,
      Plan.bind, Plan.Covered, Pure.pure]
  · intro e ctrl ok
    simp only [Edit.mainAction, Bind.bind, Plan.eval_bind, Pure.pure, Plan.eval] at ok
    split at ok <;> try contradiction
    next _ success =>
      cases ok
      refine ⟨(Edit.summon_effect (reachable_wf reach).1 success).2.2.1, ?_⟩
      unfold Edit.onEntry
      split <;> simp [Control.valid, Control.aligned, Control.ids, Control.activations]

theorem Reachable.recharge_covered (reach : Reachable cfg s) (phase : s.control = .phase .main)
    (p : Seat) (ability : (cfg.card (cfg.roster s.turn.actor).leader).any CardDef.recovery) :
    Covered cfg s (.play p .recharge) := by
  apply reach.main_covered phase
  · cases card : cfg.card (cfg.roster s.turn.actor).leader with
    | none => simp [card] at ability
    | some d =>
      simp [card] at ability
      simp [Edit.mainAction, Edit.recharge, Plan.printed, card, ability, Bind.bind,
        Plan.bind, Plan.Covered, Plan.need, Pure.pure]
  · intro e ctrl ok
    simp only [Edit.mainAction, Bind.bind, Plan.eval_bind, Pure.pure, Plan.eval] at ok
    split at ok <;> try contradiction
    next _ success =>
      cases ok
      exact ⟨(Edit.recharge_effect (reachable_wf reach).1 success).2.2.2.2.2, rfl⟩

end NarutoCard
