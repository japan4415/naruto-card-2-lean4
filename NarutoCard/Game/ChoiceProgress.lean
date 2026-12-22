import NarutoCard.Game.ChoiceCoverage

namespace NarutoCard
variable {cfg : Config} {s : GameState} {p : Seat} {r : Request}

/-- A request to reveal a trait forces a top card. Inspection already
    has a nonempty deck by validity. Both searches can be declined. -/
def Request.canContinue (r : Request) (side : PlayerState) : Prop :=
  match r with
  | .conditionalBlock _ => side.zones .deck ≠ []
  | _ => True

theorem Reachable.choice_fallback_iff (reach : Reachable cfg s) (phase : s.control = .choose p r) :
    Covered cfg s (fallback cfg s) ↔ r.canContinue (s.board p) := by
  cases r <;> simp only [fallback, phase, reach.choice_covered_iff phase,
    Request.Known, Request.canContinue]
  have own := ((reachable_wf reach).1 p.other).1.2.1 (cfg.roster p.other).leader
    (by simp [Roster.all])
  simp [Edit.present, own]

theorem Reachable.choice_step_iff (reach : Reachable cfg s) (phase : s.control = .choose p r) :
    (∃ u, Step cfg s (fallback cfg s) u) ↔ r.canContinue (s.board p) := by
  rw [← reach.choice_fallback_iff phase]
  exact ⟨fun ⟨_, st⟩ => st.covered, progress (reachable_wf reach) (by intro; simp [phase])⟩

/-- No alternative answer can make an empty reveal succeed. -/
theorem Reachable.any_choice_step_iff (reach : Reachable cfg s) (phase : s.control = .choose p r) :
    (∃ i u, Step cfg s i u) ↔ r.canContinue (s.board p) := by
  constructor
  · rintro ⟨i, u, st⟩
    cases r <;> try trivial
    intro empty
    obtain ⟨e, c, ok, _⟩ := st.action_result
    have routed := st.routed
    cases i with
    | auto => simp [Input.routed, phase, Control.player] at routed
    | play who act =>
      cases act <;> simp [Input.routed, phase] at routed
      next a =>
        subst who
        cases a <;> simp [GameState.actions, phase, Edit.play, Control.player, Plan.need,
          Plan.deny, Edit.answer, Edit.revealTop, Edit.begin, empty, Bind.bind, Plan.bind,
          Plan.eval] at ok
        next id =>
          by_cases mem : (Edit.begin cfg s.board).present id.owner id = true <;>
            simp [Edit.begin] at mem <;> simp [mem] at ok
  · intro ready
    exact ⟨_, (reach.choice_step_iff phase).mpr ready⟩

end NarutoCard
