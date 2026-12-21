import NarutoCard.Tests.Edit
import NarutoCard.Rules.Main

namespace NarutoCard.Fixture

def third : Turn := ⟨.first, 2⟩
#guard succeeds (edit.summon third (id1 7)) fun e =>
  (e.board .first).zones .field == [id1 7] &&
  (e.read (id1 1)).orientation == .rested && (e.read (id1 7)).entered == 3 &&
  refused (e.summon third (id1 8))
#guard refused (edit.summon third (id1 12))
#guard refused (edit.recharge ⟨.first, 0⟩)
#guard refused (edit.recharge ⟨.first, 1⟩)
#guard succeeds (edit.pay .first 3 [id1 2, id1 3, id1 4]) fun e =>
  let refreshed := e.refresh .first
  (e.board .first).chakra.available == 2 && (refreshed.board .first).chakra.available == 2 &&
  succeeds (refreshed.recharge third) fun f =>
    (f.board .first).chakra.available == 5 && (f.board .first).info.life == 15 &&
    (f.read (id1 0)).orientation == .rested && refused (f.recharge third)

end NarutoCard.Fixture
