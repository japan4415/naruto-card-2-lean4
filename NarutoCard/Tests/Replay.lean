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

-- On the second player's twelfth main phase, one card remains.
-- Keep the demo schedule fixed while comparing two leader effects.
private def beforeLast := (List.replicate 11 roundInputs).flatten ++ openingMoves

private def lastDraw (number : CardNo) (leader : CardDef) (cost : List CardId)
    (now : Option Bool) : Record :=
  let cfg := install demo (id2 0) number leader
  ⟨{ cfg with rulings := { loseDuringEffect := now } }, setup,
    beforeLast ++ [.play .second (.main 0 cost none)]⟩

private def lastTop := lastDraw "N-012" Cards.n012 []

private def lastExile := lastDraw "ST02-001" Cards.st02001 [id2 2] (some false)

#guard [lastTop none, lastTop (some true), lastTop (some false), lastExile].all fun r =>
  ok { r with inputs := beforeLast }.run fun s =>
    s.control == .phase .main && s.turn.actor == .second && s.turn.personal == 12 &&
    (s.board .second).zones .deck == [id2 36] && ((s.board .second).zones .hand).length == 29
#guard match (lastTop none).run with
  | .unresolved "empty before choice" => true
  | _ => false
#guard ok (lastTop (some true)).run fun s =>
  s.control == .won .first && (s.board .second).zones .deck == [] &&
  ((s.board .second).zones .hand).length == 30
#guard
  let r := lastTop (some false)
  ok r.run fun s =>
    s.control == .choose .second (.hand .top) && (s.board .second).zones .deck == [] &&
    ok (step r.config s (.play .second (.answer (.card (id2 7))))) fun t =>
      t.control == .phase .main && (t.board .second).zones .deck == [id2 7] &&
      ((t.board .second).zones .hand).length == 29 &&
      ((t.board .second).zones .hand).head? == some (id2 36)
#guard
  let r := lastExile
  ok r.run fun s =>
    s.control == .choose .second (.hand .exile) && (s.board .second).chakra.available == 4 &&
    ok (step r.config s (.play .second (.answer (.card (id2 36))))) fun t =>
      t.control == .won .first && (t.board .second).zones .deck == [] &&
      (t.board .second).zones .exile == [id2 36]

end NarutoCard.Fixture
