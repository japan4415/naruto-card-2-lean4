import NarutoCard.Tests.Power
import NarutoCard.Effects.Leader
import NarutoCard.Cards.Leaders

namespace NarutoCard.Fixture
open Cards

def withLeader (n : CardNo) (d : CardDef) :=
  Edit.begin (install demo (id1 0) n d) board

private def exchange (n : CardNo) (d : CardDef) (cost : List CardId) := do
  let (e, control) ← (withLeader n d).useMain third 0 cost none
  match control with
  | .choose p (.hand dst) => e.selectHand p dst (id1 7)
  | _ => Plan.deny "expected choice"

#guard succeeds (exchange "N-012" n012 []) fun e =>
  let s := e.board .first
  (s.zones .hand).length == 5 && (s.zones .deck).head? == some (id1 7) &&
  (s.zones .exile).isEmpty && s.chakra.available == 5
#guard succeeds (exchange "ST02-001" st02001 [id1 2]) fun e =>
  let s := e.board .first
  (s.zones .hand).length == 5 && (s.zones .deck).length == 24 &&
  s.zones .exile == [id1 7] && s.chakra.available == 4
#guard refused (exchange "ST02-001" st02001 [])
#guard refused (edit.selectHand .first .top (id1 12))
#guard succeeds ((withLeader "ST03-001" st03001).summon third (id1 7)) fun e =>
  succeeds (e.useMain third 0 [id1 2] none) fun pair =>
    succeeds (pair.1.summon third (id1 8)) fun f =>
      (f.board .first).zones .field == [id1 8, id1 7]
private def lastCard : Board := board.set .first
  { board .first with zones := (board .first).zones.put .deck [id1 12] }
#guard
  match ((Edit.begin demo lastCard).cycle third .top).eval with
  | .unresolved _ => true
  | _ => false

end NarutoCard.Fixture
