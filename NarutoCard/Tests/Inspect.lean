import NarutoCard.Tests.Reveal
import NarutoCard.Game.Replay

namespace NarutoCard.Fixture

private def cfg := install demo (id2 7) "N-021" (sample "N-021")
private def state : GameState :=
  let z := (board .second).zones.transfer .hand .support (id2 7)
  ⟨board.set .second { board .second with zones := z }, third, .window window⟩

private def respond := replay cfg state [
    .play .second (.support reply), .play .first .pass, .play .second .pass, .auto]

#guard ok respond fun s =>
  s.control == .choose .second (.inspect ⟨some attack, []⟩) &&
  (s.board .second).zones .field == [id2 7] && (s.board .second).info.reveals == [] &&
  ok (step cfg s (.play .second (.answer (.place true)))) fun u =>
    u.turn == third && u.control == .combat attack &&
    (u.board .second).zones .deck == (((board .second).zones .deck).drop 1 ++ [id2 12])

#guard ok respond fun s =>
  ok (step cfg s (.play .second (.answer (.place false)))) fun u =>
    (u.board .second).zones .deck == (board .second).zones .deck

#guard ok respond fun s =>
  match step cfg s (.play .first (.answer (.place true))) with
  | .illegal _ => true
  | _ => false

end NarutoCard.Fixture
