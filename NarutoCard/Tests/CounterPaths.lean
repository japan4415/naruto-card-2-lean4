import NarutoCard.Tests.DefensePaths

namespace NarutoCard.Fixture.Paths

/-- Hypothesis: resolve the reply first, without refunding a negated cost. -/
private def counter (n : CardNo) (c a negate : CardId) : ExampleRun :=
  let r := twoAttacks c a [negate]
  let p := a.owner
  let q := c.owner
  let choices := { r.config.rulings with newestFirst := some true, refundNegated := some false }
  let start := { r with
    config := { r.config with rulings := choices }
    inputs := r.inputs ++ [activate c [⟨q, 2⟩] []] }
  ⟨n, start, .play p (.support ⟨negate, [⟨p, 2⟩], [], some 0⟩),
    [.play q .pass, .play p .pass, .auto, .auto, .auto]⟩

private def denyHeal := counter "N-009" (id2 7) (id1 7) (id1 14)
private def denyStop := counter "N-016" (id1 13) (id2 13) (id2 11)

def counters := [denyHeal, denyStop]

private def afterCounter (p : Seat) (n : Nat) (src dst : CardId) (s : GameState) : Bool :=
  let a := s.board p
  let d := s.board p.other
  a.info.life == 14 && d.info.life == n &&
    a.chakra.available == 4 && d.chakra.available == 4 &&
    a.zones .support == [] && d.zones .support == [] && d.zones .field == [] &&
    a.zones .trash == [src] && d.zones .trash == [dst]

#guard ok denyHeal.result (afterCounter .first 14 (id1 14) (id2 7))
#guard ok denyStop.result (afterCounter .second 13 (id2 11) (id1 13))

set_option maxHeartbeats 3000000 in
theorem counters_checked : counters.all ExampleRun.check = true := by decide +kernel

end NarutoCard.Fixture.Paths
