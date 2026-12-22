import NarutoCard.Game.Step
import NarutoCard.Tests.Actions

namespace NarutoCard.Fixture

def mainState : GameState := ⟨board, third, .phase .main⟩

def ok {α : Type} (r : Outcome α) (test : α → Bool) : Bool :=
  match r with
  | .ok a => test a
  | _ => false

#guard ok (stepWithEvents demo mainState (.play .first .endMain)) fun (_, es) => es.isEmpty

-- A lethal hit reports one KO. The following input starts with an empty log.
#guard succeeds battle fun e =>
  let f := e.status (id2 8) fun u => { u with wounds := 4 }
  succeeds (f.declare third (id1 0) (id2 8)) fun (g, a) =>
    ok (stepWithEvents demo ⟨g.board, third, .combat a⟩ .auto) fun (s, es) =>
      es == [.ko [id2 8]] && (s.board .second).zones .trash == [id2 8] &&
      ok (stepWithEvents demo s (.play .first .endMain)) fun (_, next) => next.isEmpty

private def critical : GameState :=
  { mainState with board := (edit.info .second fun i => { i with life := 1 }).board }

#guard ok (step demo critical (.play .first (.attack (id1 0) (id2 0)))) fun s =>
  s.control == .declared attack && ok (step demo s .auto) fun u =>
    u.control == .combat attack && ok (step demo u .auto) fun v =>
      v.control == .won .first && (v.board .second).info.life == 0 &&
      match step demo v (.play .first .endMain) with
      | .illegal "game over" => true
      | _ => false

#guard ok (step demo mainState (.play .first .endMain)) fun s =>
  s.turn == third && s.control == .phase .endTurn && ok (step demo s .auto) fun t =>
    t.turn == third.next && t.control == .phase .refresh

example : ∃ t, Step demo mainState (.play .first .endMain) t := by
  exact ⟨_, step_sound rfl⟩

example : Reject demo mainState (.play .second .endMain) "wrong player or automatic step" :=
  illegal_sound rfl

end NarutoCard.Fixture
