import NarutoCard.Rules.Attack
import NarutoCard.Tests.Main

namespace NarutoCard.Fixture

def battle : Plan (Edit demo board) := do
  let a ← edit.enter ⟨.first, 0⟩ .first .hand (id1 7)
  let b ← a.enter ⟨.first, 1⟩ .second .hand (id2 8)
  return b.rest (id2 8)

private def strike (e : Edit demo board) (src dst : CardId) := do
  let (a, attack) ← e.declare third src dst
  a.resolve attack

#guard refused (edit.declare ⟨.first, 0⟩ (id1 0) (id2 0))
#guard refused (edit.declare ⟨.first, 1⟩ (id2 0) (id1 0))
#guard refused (edit.declare third (id2 0) (id1 0))
#guard refused do
  let a ← edit.summon third (id1 7)
  a.declare third (id1 7) (id2 0)
#guard succeeds battle fun e =>
  refused ((e.refresh .second).declare third (id1 0) (id2 8)) &&
  succeeds (strike e (id1 7) (id2 0)) fun f =>
    (f.board .second).info.life == 15 && (f.read (id1 7)).orientation == .rested &&
    refused (f.declare third (id1 7) (id2 0))
#guard succeeds battle fun e =>
  succeeds (strike e (id1 0) (id2 8)) fun f =>
    f.events.isEmpty && (f.read (id2 8)).wounds == 3 && (f.read (id1 0)).wounds == 0 &&
    (f.finishTurn.read (id2 8)).wounds == 0 &&
    succeeds (strike (f.status (id1 7) fun u => { u with bonus := 1 }) (id1 7) (id2 8)) fun g =>
      (g.board .second).zones .trash == [id2 8] && (g.board .second).zones .field == [] &&
      g.events == [.ko [id2 8]] && (g.read (id1 7)).wounds == 0

end NarutoCard.Fixture
