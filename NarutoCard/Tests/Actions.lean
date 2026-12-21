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

end NarutoCard.Fixture
