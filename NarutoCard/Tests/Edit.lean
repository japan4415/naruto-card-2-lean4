import NarutoCard.Game.Edit
import NarutoCard.Tests.Init

namespace NarutoCard.Fixture

def schedule : Schedule := ⟨5, 2, true, 1, 2⟩
def board : Board := setup.side demo schedule
def edit := Edit.begin demo board
def id1 (n : Nat) : CardId := ⟨.first, n⟩
def id2 (n : Nat) : CardId := ⟨.second, n⟩

def succeeds {α : Type} (plan : Plan α) (test : α → Bool) : Bool :=
  match plan.eval with
  | .ok a => test a
  | _ => false

def refused {α : Type} (plan : Plan α) : Bool :=
  match plan.eval with
  | .illegal _ => true
  | _ => false

#guard succeeds (edit.draw .first 2) fun e =>
  (e.board .first).zones .hand == [13, 12, 7, 8, 9, 10, 11].map id1 &&
  ((e.board .first).zones .deck).head? == some (id1 14) &&
  (e.board .second).zones .deck == (board .second).zones .deck
#guard refused do
  let t ← edit.pay .first 1 [id1 2]
  t.pay .first 2 [id1 3, id1 2]
#guard refused (edit.shuffle .second ((board .first).zones .deck))
#guard refused (edit.move .first .hand .field (id2 8))

#guard succeeds (edit.draw .first 24) fun e =>
  (e.board .first).zones .deck == [id1 36] &&
  ((e.board .first).zones .hand).head? == some (id1 35)
#guard match (edit.draw .first 26).eval with
  | .unresolved _ => true
  | _ => false

end NarutoCard.Fixture
