import NarutoCard.Cards.EX
import NarutoCard.Effects.EX
import NarutoCard.Tests.Power

namespace NarutoCard.Fixture
open Cards

def exField (n : CardNo) (d : CardDef) := do
  let cfg := install (install demo (id1 9) n d) (id1 12) n d
  let e ← (Edit.begin cfg board).summon third (id1 7)
  let f ← e.enter third .first .hand (id1 8)
  return (f.addPower (id1 7) 7).addPower (id1 8) 7

#guard succeeds (exField "N-003" n003) fun e =>
  refused (e.playEX third (id1 9) (id1 7) (id1 7)) &&
  refused (e.summon third (id1 9)) &&
  refused ((e.status (id1 8) (fun s => { s with bonus := 6 })).playEX third
    (id1 9) (id1 7) (id1 8)) &&
  succeeds (e.playEX third (id1 9) (id1 7) (id1 8)) fun x =>
    let f := x.1
    f.events == [.exCost [id1 7, id1 8]] &&
    (f.board .first).zones .field == [id1 9] &&
    (f.board .first).zones .trash == [id1 8, id1 7] &&
    x.2 == .choose .first (.twin (id1 9)) &&
    succeeds (f.answer third .first (.twin (id1 9)) .skip) (fun _ => true) &&
    match (f.answer third .first (.twin (id1 9)) (.search .deck (id1 12) none)).eval with
    | .unresolved _ => true
    | _ => false

#guard succeeds (exField "N-014" n014) fun e =>
  succeeds (e.playEX third (id1 9) (id1 7) (id1 8)) fun x =>
    x.2 == .choose .first (.block 4) &&
    succeeds (x.1.answer third .first (.block 4) (.card (id2 0))) fun f =>
      refused (f.declare third.next (id2 0) (id1 0)) &&
      succeeds (f.declare third.next.next.next (id2 0) (id1 0)) (fun _ => true)

private def twinConfig : Config :=
  { install (install demo (id1 9) "N-003" n003) (id1 12) "N-003" n003 with
    rulings := { sameCard := some .number, shuffleSearch := some true } }
private def search (xs : List CardId) := do
  let a := Edit.begin twinConfig board
  let e ← a.enter third .first .hand (id1 9)
  e.answer third .first (.twin (id1 9)) (.search .deck (id1 12) (some xs))

#guard refused ((Edit.begin twinConfig board).summon third (id1 9))
#guard refused (search (board .first |>.zones .deck))
#guard succeeds (search (((board .first).zones .deck).drop 1).reverse) fun e =>
  (e.read (id1 12)).muted && ((e.board .first).zones .deck).head? == some (id1 36)

end NarutoCard.Fixture
