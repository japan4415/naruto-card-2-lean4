import NarutoCard.Game.PlayerCoverage
import NarutoCard.Game.CombatCoverage
import NarutoCard.Game.ResolutionCriteria

namespace NarutoCard
variable {cfg : Config} {s : GameState}

/-- The extra information used at one automatic boundary. Unrouted
    inputs are decidable violations, including all inputs after a win. -/
def AutomaticKnown (cfg : Config) (s : GameState) : Prop :=
  let e := Edit.begin cfg s.board
  match s.control with
  | .phase .draw => (if s.turn.number = 1 then 1 else 2) ≤
      ((s.board s.turn.actor).zones .deck).length
  | .declared a => (e.attackEffect a).NeedsPriority s.turn a →
      cfg.rulings.defenderFirst.isSome = true
  | .combat a => e.CombatKnown a
  | .resolving a q => e.SupportKnown s.turn a q
  | _ => True

theorem Reachable.auto_covered_iff (reach : Reachable cfg s) :
    Covered cfg s .auto ↔ AutomaticKnown cfg s := by
  unfold AutomaticKnown
  cases phase : s.control with
  | phase p =>
    cases p
    · exact iff_of_true (reach.refresh_covered phase _) trivial
    · exact reach.draw_covered_iff phase
    · exact iff_of_true (covered_unrouted cfg (by rw [phase]; rfl)) trivial
    · exact iff_of_true (reach.end_turn_covered phase _) trivial
  | declared a => exact reach.declared_covered_iff phase
  | combat a => exact reach.combat_covered_iff phase
  | resolving a q =>
    rw [reach.resolveSupport_covered_iff phase]
    exact Edit.support_covered_iff ..
  | _ => exact iff_of_true (covered_unrouted cfg (by rw [phase]; rfl)) trivial

def Input.Known (cfg : Config) (s : GameState) : Input → Prop
  | .auto => AutomaticKnown cfg s
  | .play who act => PlayerKnown cfg s who act

/-- Characterization for all reachable states and all inputs in the
    current model. It does not assert that every condition is met. -/
theorem Reachable.covered_iff_known (reach : Reachable cfg s) (i : Input) :
    Covered cfg s i ↔ i.Known cfg s := by
  cases i
  · exact reach.auto_covered_iff
  · exact reach.player_covered_iff _ _

theorem Reachable.step_iff_known (reach : Reachable cfg s) (i : Input) :
    (∃ u, Step cfg s i u) ↔ i.Known cfg s ∧ (rules cfg s i).Premises := by
  rw [can_step_iff, reach.covered_iff_known]

theorem Reachable.gap_iff (reach : Reachable cfg s) (i : Input) :
    ¬ i.Known cfg s ↔
      (∃ q, step cfg s i = .unresolved q) ∨ (∃ m, step cfg s i = .unsupported m) := by
  rw [← reach.covered_iff_known, not_covered_iff]

end NarutoCard
