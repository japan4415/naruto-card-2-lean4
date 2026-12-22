module

public import NarutoCard.Cards.Power

@[expose] public section

namespace NarutoCard.Cards
-- Public leaders, research §5. Only the destination of the chosen hand card differs
-- in the cycle operation. Costs are paid by the common activation rule.
def n012 := demoLeader ⟨0, 0, .once, .cycle .top⟩
def st02001 := starterLeader ⟨0, 1, .once, .cycle .exile⟩
def st03001 := starterLeader ⟨0, 1, .once, .readySummon 1⟩
end NarutoCard.Cards
