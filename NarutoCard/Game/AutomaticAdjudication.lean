import NarutoCard.Game.InputCoverage

namespace NarutoCard
variable {cfg : Config} {s : GameState}

/-- Any missing information in an automatic step is encountered
    within the action, before adjudication and control validation. -/
theorem Reachable.covered_of_automatic (reach : Reachable cfg s)
    (act : (s.actions cfg .auto).Covered) : Covered cfg s .auto := by
  cases phase : s.control with
  | phase p =>
    cases p
    · exact reach.refresh_covered phase _
    · apply (reach.draw_covered_iff phase).mpr
      apply Classical.byContradiction
      intro short
      simp [GameState.actions, phase, Edit.automatic, reach.demo, Edition.schedule,
        Plan.known, Bind.bind, Plan.bind, Plan.Covered, Edit.draw, Edit.begin,
        Schedule.drawCount, short] at act
    · exact covered_unrouted cfg (by rw [phase]; rfl)
    · exact reach.end_turn_covered phase _
  | declared a =>
    apply (reach.declared_covered_iff phase).mpr
    rintro ⟨p, candidate⟩
    cases order : cfg.rulings.defenderFirst with
    | some => rfl
    | none =>
      cases p <;> simp [GameState.actions, phase, Edit.automatic, Edit.openWindow, candidate,
        Plan.known, order, Bind.bind, Plan.bind, Plan.Covered] at act
  | combat a =>
    simp only [GameState.actions, phase, Edit.automatic, Bind.bind] at act
    exact (reach.combat_covered_iff phase).mpr ((Edit.resolve_covered_iff ..).mp act.left)
  | resolving a q =>
    simp only [GameState.actions, phase, Edit.automatic, Bind.bind] at act
    exact (reach.resolveSupport_covered_iff phase).mpr act.left
  | _ => exact covered_unrouted cfg (by rw [phase]; rfl)

end NarutoCard
