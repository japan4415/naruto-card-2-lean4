import NarutoCard.Game.Actions
import NarutoCard.Tests.Resolve
import NarutoCard.Tests.Leader

namespace NarutoCard.Fixture

private def waiting := Control.choose .first (.hand .top)
#guard refused (edit.play third waiting .second (.answer (.card (id1 7))))
#guard refused (edit.play third waiting .first (.summon (id1 7)))
#guard refused (edit.automatic third waiting)
#guard succeeds (edit.play third waiting .first (.answer (.card (id1 7)))) fun x =>
  x.2 == .phase .main && ((x.1.board .first).zones .deck).head? == some (id1 7)
#guard refused (edit.play third (.window window) .first .pass)
#guard refused (edit.play third (.window window) .second .endMain)
#guard refused (edit.play third (.phase .main) .first .pass)
#guard refused (edit.play third (.phase .main) .second .endMain)
#guard refused (edit.automatic third (.phase .main))
#guard succeeds (edit.automatic third (.declared attack)) fun x => x.2 == .combat attack
#guard succeeds ((support "N-008" Cards.n008).setSupport .second (id2 7)) fun e =>
  match (e.automatic third (.declared attack)).eval with
  | .unresolved "first response" => true
  | _ => false

-- Synthetic timing probe. No printed card in the registry is assigned this trigger.
private def triggerConfig : Config :=
  let d := { Cards.n001 with onAttack := some (.boostSelf 3) }
  let cfg := install (install demo (id1 0) "probe" d) (id2 7) "N-008" Cards.n008
  { cfg with rulings := { defenderFirst := some true } }

#guard succeeds ((Edit.begin triggerConfig board).setSupport .second (id2 7)) fun e =>
  succeeds (e.mainAction third (.attack (id1 0) (id2 0))) fun x =>
    (x.1.read (id1 0)).bonus == 0 &&
    succeeds (x.1.automatic third x.2) fun y =>
      y.2 == .window window && (y.1.read (id1 0)).bonus == 3 &&
      succeeds (y.1.play third y.2 .second .pass) fun z =>
        (z.1.read (id1 0)).bonus == 3 &&
        (z.1.finishTurn.read (id1 0)).bonus == 0

-- No ruling about priority is required when neither side can open.
private def attackerHand (d : CardDef) :=
  Edit.begin (install demo (id1 7) "probe" d) board
#guard ((attackerHand Cards.wipe).openWindow third attack).eval == .ok (.combat attack)
#guard ((attackerHand Cards.n008).openWindow third attack).eval == .ok (.combat attack)
#guard ((attackerHand Cards.n016).openWindow third attack).eval == .ok (.combat attack)
#guard ((attackerHand Cards.n002).openWindow third attack).eval == .ok (.combat attack)
#guard succeeds ((attackerHand Cards.n002).summon third (id1 8)) fun e =>
  (e.openWindow third attack).eval == .unresolved "first response"
#guard succeeds ((support "N-010" Cards.n010).setSupport .second (id2 7)) fun e =>
  (e.openWindow third attack).eval == .ok (.combat attack) &&
  succeeds (e.summon third (id1 7)) fun f =>
    (f.openWindow third attack).eval == .unresolved "first response"
#guard succeeds ((support "N-008" Cards.n008).setSupport .second (id2 7)) fun e =>
  succeeds (e.pay .second 5 [id2 2, id2 3, id2 4, id2 5, id2 6]) fun f =>
    (f.openWindow third attack).eval == .ok (.combat attack)

end NarutoCard.Fixture
