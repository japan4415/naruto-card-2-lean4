import NarutoCard.Game.MainAdjudication

namespace NarutoCard
variable {cfg : Config} {s : GameState}

theorem Reachable.covered_of_player (reach : Reachable cfg s) {who : Seat} {a : Action}
    (act : (s.actions cfg (.play who a)).Covered) : Covered cfg s (.play who a) := by
  cases route : (Input.play who a).routed s.turn s.control
  · exact covered_unrouted cfg route
  cases phase : s.control <;> simp [Input.routed, phase] at route
  case phase p =>
    cases p <;> simp at route
    obtain ⟨rfl, _⟩ := route
    simp only [GameState.actions, phase, Edit.play, Control.player, Plan.need,
      Bind.bind, Plan.bind, Plan.Covered] at act
    exact reach.covered_of_main phase (act trivial)
  case window w =>
    cases a <;> simp at route <;> subst who
    case support r =>
      simp only [GameState.actions, phase, Edit.play, Control.player, Plan.need,
        Bind.bind, Plan.bind, Plan.Covered] at act
      exact (reach.window_support_iff phase r).mpr
        ((Edit.respond_covered_iff (reachable_wf reach).1 reach.demo ..).mp (act trivial).left)
    case pass =>
      apply (reach.pass_covered_iff phase).mpr
      intro passed many
      cases order : cfg.rulings.newestFirst with
      | some => rfl
      | none =>
        simp [GameState.actions, phase, Edit.play, Control.player, Plan.need, Window.pass,
          passed, Window.close, Nat.not_le.mpr many, Plan.known, order, Bind.bind, Plan.bind,
          Plan.Covered] at act
  case choose p r =>
    cases a <;> simp at route <;> subst who
    apply (reach.answer_covered_iff phase _).mpr
    cases r <;> simp only [GameState.actions, phase, Edit.play, Control.player, Plan.need,
      Bind.bind, Plan.bind, Plan.Covered] at act <;> exact (act trivial).left

end NarutoCard
