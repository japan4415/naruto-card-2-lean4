import NarutoCard.Tests.Targets

namespace NarutoCard.Fixture
open Cards

private def doubled (r : Rulings) := do
  let cfg := install demo (id1 8) "N-002" n002
  let e := Edit.begin { cfg with rulings := r } board
  let f ← e.enter ⟨.first, 0⟩ .first .hand (id1 7)
  let (g, w) ← f.respond third { attack := none, priority := .first }
    { card := id1 8, cost := [id1 2], targets := [id1 7] }
  let [a] := w.pending | Plan.deny "one activation"
  let (h, _) ← g.resolveSupport third a ⟨none, []⟩
  return h

#guard succeeds (doubled {}) fun e =>
  let f := e.addPower (id1 7) 3
  (e.board .first).zones .field == [id1 8, id1 7] &&
  (e.offense (id1 7)).eval == .ok ⟨2, 6⟩ &&
  (f.offense (id1 7)).eval == .unresolved "power modifier order" &&
  (f.finishTurn.offense (id1 7)).eval == .ok ⟨2, 3⟩ &&
  succeeds (f.declare third (id1 7) (id2 0)) fun x =>
    succeeds (x.1.resolve x.2) fun h => (h.board .second).info.life == 15

#guard succeeds (doubled { addBeforeDouble := some true }) fun e =>
  ((e.addPower (id1 7) 3).offense (id1 7)).eval == .ok ⟨2, 12⟩
#guard succeeds (doubled { addBeforeDouble := some false }) fun e =>
  ((e.addPower (id1 7) 3).offense (id1 7)).eval == .ok ⟨2, 9⟩

end NarutoCard.Fixture
