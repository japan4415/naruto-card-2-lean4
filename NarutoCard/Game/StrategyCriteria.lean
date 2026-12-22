import NarutoCard.Game.InputCoverage
import NarutoCard.Game.ChoiceProgress

namespace NarutoCard
variable {cfg : Config} {s : GameState}

/-- Does the fixed strategy have a next step? This condition only
    mentions information requested by the pending control point. -/
def StrategyReady (cfg : Config) (s : GameState) : Prop :=
  match s.control with
  | .won _ => False
  | .choose who r => r.canContinue (s.board who)
  | .window w =>
    w.passed = true → 1 < w.pending.length → cfg.rulings.newestFirst.isSome = true
  | _ => AutomaticKnown cfg s

theorem Reachable.strategy_iff (reach : Reachable cfg s) :
    (∃ u, Step cfg s (fallback cfg s) u) ↔ StrategyReady cfg s := by
  by_cases playing : Playing s
  · have step : (∃ u, Step cfg s (fallback cfg s) u) ↔ Covered cfg s (fallback cfg s) :=
      ⟨fun ⟨_, st⟩ => st.covered, progress (reachable_wf reach) playing⟩
    rw [step]
    unfold StrategyReady
    cases phase : s.control with
    | won who => exact False.elim (playing who phase)
    | choose who req => exact reach.choice_fallback_iff phase
    | window w => simpa [fallback, phase] using reach.pass_covered_iff phase
    | phase p =>
      cases p <;> simp only [fallback, phase, reach.auto_covered_iff]
      exact iff_of_true (reach.end_main phase).covered (by simp [AutomaticKnown, phase])
    | _ => simp only [fallback, phase, reach.auto_covered_iff]
  · refine iff_of_false (fun ⟨_, st⟩ => playing (fun _ h => terminal_stops h st)) ?_
    intro ready
    apply playing
    intro who over
    simp [StrategyReady, over] at ready

theorem covers_strategy_iff (cfg : Config) :
    CoversStrategy cfg ↔ ∀ s, Reachable cfg s → Playing s → StrategyReady cfg s := by
  constructor
  · exact fun total _ reach playing =>
      reach.strategy_iff.mp (progress (reachable_wf reach) playing (total _ reach playing))
  · intro total s reach playing
    obtain ⟨_, st⟩ := reach.strategy_iff.mpr (total s reach playing)
    exact st.covered

end NarutoCard
