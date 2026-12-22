import NarutoCard.Game.DrawCoverage
import NarutoCard.Tests.InitialPaths

namespace NarutoCard.Fixture.Paths

private def round : List Input :=
  [.auto, .auto, .play .second .endMain, .auto, .auto, .auto, .play .first .endMain, .auto]

/-- Seat.second starts. N-022 puts an extra card from its deck onto
    the field on turn one. The starter has just one card left on turn 25. -/
def beforeShortDraw : Record :=
  let first := [.auto, .auto, .play .second (.summon (id2 7)),
    .play .second (.singleEX (id2 16) (id2 7))] ++ round.drop 2
  ⟨{ Integrated.cfg with rulings := {} }, order .second [id2 16],
    first ++ (List.replicate 11 round).flatten ++ [.auto]⟩

#guard beforeShortDraw.inputs.length == 99
#guard beforeShortDraw.config.key (id2 16) == ⟨"N-022", "demo-2026-12"⟩

-- The same order, omitting just the EX play, lets the starter draw both
-- remaining cards and the opponent wins at this boundary.
#guard
  let inputs := beforeShortDraw.inputs.erase (.play .second (.singleEX (id2 16) (id2 7)))
  ok ({ beforeShortDraw with inputs := inputs ++ [.auto] } : Record).run fun s =>
    s.control == .won .first && ((s.board .second).zones .deck).isEmpty

#guard ok beforeShortDraw.run fun s =>
  s.control == .phase .draw && s.turn.number == 25 && s.turn.actor == .second &&
    ((s.board .second).zones .deck).length == 1 && ((s.board .first).zones .deck).length == 1
#guard match ({ beforeShortDraw with inputs := beforeShortDraw.inputs ++ [.auto] } : Record).run with
  | .unresolved "deck exhaustion during draw" => true
  | _ => false

private def oneLeft (s : GameState) :=
  s.control == .phase .draw && s.turn.number == 25 && s.turn.actor == .second &&
    ((s.board .second).zones .deck).length == 1

set_option maxHeartbeats 15000000 in
private theorem reached : ok beforeShortDraw.run oneLeft = true := by decide +kernel

theorem reachable_short_draw :
    ∃ s, beforeShortDraw.run = .ok s ∧ Reachable beforeShortDraw.config s ∧
      Playing s ∧ s.control = .phase .draw ∧ s.turn.number = 25 ∧
      ((s.board s.turn.actor).zones .deck).length = 1 ∧
      step beforeShortDraw.config s (fallback beforeShortDraw.config s) =
        .unresolved "deck exhaustion during draw" := by
  have checked := reached
  cases result : beforeShortDraw.run with
  | ok s =>
    have reach := Record.reachable result
    simp [result, ok, oneLeft] at checked
    obtain ⟨⟨⟨phase, number⟩, actor⟩, left⟩ := checked
    refine ⟨s, rfl, reach, (fun p => by simp [phase]), phase, number, by rwa [actor], ?_⟩
    simp only [fallback, phase]
    apply reach.draw_short phase
    simp [number, actor, left]
  | _ => simp [result, ok] at checked

theorem strategy_gap : ¬ CoversStrategy beforeShortDraw.config := by
  obtain ⟨s, _, reach, playing, _, _, _, gap⟩ := reachable_short_draw
  exact fun total => not_covered_iff.mpr (.inl ⟨_, gap⟩) (total s reach playing)

/-- The model cannot replace this automatic draw by another input. -/
theorem short_draw_stalls :
    ∃ s, Reachable beforeShortDraw.config s ∧ Playing s ∧
      ∀ i t, ¬ Step beforeShortDraw.config s i t := by
  obtain ⟨s, _, reach, playing, phase, _, _, gap⟩ := reachable_short_draw
  refine ⟨s, reach, playing, ?_⟩
  intro i t st
  cases i with
  | auto =>
    simp only [fallback, phase] at gap
    rw [step_complete st] at gap
    contradiction
  | play p a => simpa [phase, Control.player] using st.player

end NarutoCard.Fixture.Paths
