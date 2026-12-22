import NarutoCard.Game.AnyStep
import NarutoCard.Tests.DefensePaths

namespace NarutoCard.Fixture.Paths

/-- N-018 and N-009 are pending. The defender has passed once.
    The ordering of multiple supports is deliberately unspecified. -/
def beforeSecondPass : Record :=
  let start := twoAttacks (id2 7) (id1 7) [id1 14, id1 8]
  { start with inputs := start.inputs ++ [activate (id2 7) [id2 2] [],
      .play .first (.support ⟨id1 14, [id1 2], [], some 0⟩), .play .second .pass] }

private def extra := activate (id1 8) [id1 3] [id1 7]
private def cfg := beforeSecondPass.config

private def blocked (s : GameState) :=
  match step cfg s (fallback cfg s) with
  | .unresolved "multiple support resolution order" => true
  | _ => false

private def thirdPending (s : GameState) :=
  match s.control with
  | .window w => w.priority == Seat.second && !w.passed &&
    w.pending.map Activation.serial == [2, 1, 0] &&
    (s.board .first).chakra.available == 3 && (s.board .second).chakra.available == 4
  | _ => false

#guard cfg.rulings.newestFirst == none
#guard ok beforeSecondPass.run fun s => fallback cfg s == .play .first .pass &&
  blocked s && ok (step cfg s extra) thirdPending

-- The cost already used by N-009 is still unavailable.
#guard ok beforeSecondPass.run fun s =>
  match step cfg s (activate (id1 8) [id1 2] [id1 7]) with
  | .illegal "chakra" => true
  | _ => false

set_option maxHeartbeats 4000000 in
private theorem can_reply :
    (ok beforeSecondPass.run fun s => blocked s && ok (step cfg s extra) thirdPending) = true :=
  by decide +kernel

theorem pass_gap_with_reply :
    ∃ s, Reachable beforeSecondPass.config s ∧ ¬ StrategyReady beforeSecondPass.config s ∧
      AlternativeReply beforeSecondPass.config s ∧
      ∃ u, Step beforeSecondPass.config s (activate (id1 8) [id1 3] [id1 7]) u := by
  have checked := can_reply
  cases result : beforeSecondPass.run with
  | ok s =>
    have reach := Record.reachable result
    simp only [result, ok, Bool.and_eq_true] at checked
    have gap : step cfg s (fallback cfg s) = .unresolved "multiple support resolution order" := by
      have h := checked.1
      unfold blocked at h
      split at h <;> first | contradiction | assumption
    have stuck : ¬ StrategyReady cfg s := by
      intro ready
      obtain ⟨_, st⟩ := reach.strategy_iff.mpr ready
      unfold cfg at gap
      rw [step_complete st] at gap
      contradiction
    have plays : ∃ u, Step cfg s extra u := by
      have h := checked.2
      unfold ok at h
      split at h <;> first | contradiction | exact ⟨_, step_sound (by assumption)⟩
    exact ⟨s, reach, stuck, (reach.any_step_iff.mp ⟨extra, plays⟩).resolve_left stuck, plays⟩
  | _ => simp [result, ok] at checked

end NarutoCard.Fixture.Paths
