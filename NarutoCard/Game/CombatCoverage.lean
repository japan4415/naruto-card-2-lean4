import NarutoCard.Game.DamageCoverage
import NarutoCard.Game.PriorityCoverage

namespace NarutoCard
variable {cfg : Config} {s : GameState} {a : Attack}

theorem Reachable.declared_covered (reach : Reachable cfg s) (phase : s.control = .declared a)
    (order : ((Edit.begin cfg s.board).attackEffect a).NeedsPriority s.turn a →
      cfg.rulings.defenderFirst.isSome = true) (i : Input) : Covered cfg s i := by
  cases i with
  | auto => exact (reach.declared_covered_iff phase).mpr order
  | play p act => exact covered_unrouted cfg (by cases act <;> rw [phase] <;> rfl)

theorem Reachable.combat_covered_iff (reach : Reachable cfg s) (phase : s.control = .combat a) :
    Covered cfg s .auto ↔ (Edit.begin cfg s.board).CombatKnown a := by
  let e := Edit.begin cfg s.board
  rw [← Edit.resolve_covered_iff]
  constructor
  · intro covered
    have actions := Plan.Covered.left covered
    simp only [GameState.actions, phase, Edit.automatic, Bind.bind] at actions
    exact actions.left
  · intro known
    rcases Plan.decides known with ⟨f, success⟩ | ⟨_, bad⟩
    · have action : (s.actions cfg .auto).eval = .ok (f, .phase .main) := by
        simp [GameState.actions, phase, Edit.automatic, Bind.bind, Plan.eval_bind,
          success, Pure.pure, Plan.eval]
      have sides := (Control.valid_spec.mp (reachable_wf reach).2).1
      simp [phase, Control.aligned, Attack.aligned] at sides
      have neq : a.source.id.owner ≠ a.target.id.owner := by
        rw [sides.1, sides.2]
        cases s.turn.actor <;> decide
      have alive := (reach.live (by rw [phase]; rfl)).survives a.source.id.owner
      apply covered_with_survivor (p := a.source.id.owner) reach.demo action _ rfl
      simpa [defeated, exhausted, Edit.resolve_no_counter neq success, Edit.begin] using alive
    · exact False.elim ((e.resolve_premises (reachable_wf reach).1 a).no_reject
        (Plan.eval_illegal.mp bad))

theorem Reachable.combat_covered (reach : Reachable cfg s) (phase : s.control = .combat a)
    (known : (Edit.begin cfg s.board).CombatKnown a) (i : Input) : Covered cfg s i := by
  cases i with
  | auto => exact (reach.combat_covered_iff phase).mpr known
  | play p act => exact covered_unrouted cfg (by cases act <;> rw [phase] <;> rfl)

theorem Reachable.stopped_covered (reach : Reachable cfg s) (phase : s.control = .combat a)
    (stopped : a.stopped = true) (i : Input) : Covered cfg s i :=
  reach.combat_covered phase (by simp [Edit.CombatKnown, stopped]) i

end NarutoCard
