import NarutoCard.Tests.Step
import NarutoCard.Cards.Registry

namespace NarutoCard.Fixture

def sample (s : String) := (Cards.lookup s).getD Cards.plain
def revealCfg (top : String) :=
  install (install demo (id1 7) "N-013" (sample "N-013")) (id1 12) top (sample top)

private def checkLock (top : String) (expected : Option Nat) :=
  let cfg := revealCfg top
  ok (step cfg mainState (.play .first (.summon (id1 7)))) fun s =>
    (s.board .first).info.reveals == [] &&
    s.control == .choose .first (.conditionalBlock "うちは一族") &&
    ok (step cfg s (.play .first (.answer (.card (id2 0))))) fun t =>
      (t.board .first).info.reveals == [id1 12] &&
      (t.board .first).zones .deck == (s.board .first).zones .deck &&
      ((t.board .second).info.status (id2 0)).blockedTurn == expected

#guard checkLock "N-016" (some 4)
#guard checkLock "N-019" none

end NarutoCard.Fixture
