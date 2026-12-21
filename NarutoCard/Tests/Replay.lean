import NarutoCard.Game.Replay
import NarutoCard.Tests.Step

namespace NarutoCard.Fixture

def openingMoves : List Input :=
  [.auto, .auto, .play .first .endMain, .auto, .auto, .auto]

def record (is : List Input) : Record := ⟨demo, setup, is⟩

#guard ok (record openingMoves).run fun s =>
  s.turn == ⟨.first, 1⟩ && s.control == .phase .main &&
  opening s .first == (15, 6, 24, 5) && opening s .second == (17, 7, 23, 5)

#guard match (record (openingMoves ++ [.play .first .recharge])).run with
  | .illegal _ => true
  | _ => false

def thirdMain := openingMoves ++ [.play .second .endMain, .auto, .auto, .auto]
def firstAttack := thirdMain ++ [.play .first (.attack (id1 0) (id2 0)), .auto, .auto]

#guard ok (record firstAttack).run fun s =>
  s.control == .phase .main && s.turn == third && (s.board .second).info.life == 16

#guard match (record (firstAttack ++ [.play .first .recharge])).run with
  | .illegal "leader rested" => true
  | _ => false

-- After twelve rounds the starter draws the final two cards on turn 25.
private def roundInputs : List Input :=
  [.auto, .auto, .play .first .endMain, .auto, .auto, .auto, .play .second .endMain, .auto]
private def round12 := (List.replicate 12 roundInputs).flatten

#guard ok (record round12).run fun s =>
  ((s.board .first).zones .deck).length == 2 && ((s.board .second).zones .deck).length == 1
#guard ok (record (round12 ++ [.auto, .auto])).run fun s =>
  s.control == .won .second && ((s.board .first).zones .deck).isEmpty
#guard match (record (round12 ++ [.auto, .auto, .play .first .endMain])).run with
  | .illegal "game over" => true
  | _ => false

end NarutoCard.Fixture
