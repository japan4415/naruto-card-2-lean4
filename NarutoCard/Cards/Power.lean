module

public import NarutoCard.Model.Catalog

@[expose] public section

namespace NarutoCard.Cards

/-- Research §5. Partial records only. Missing color/HP is not inferred. -/
def demoLeader (main : Ability) : CardDef :=
  { revision := "demo-2026-12", kind := .leader, life := some 15,
    offense := some ⟨1, 3⟩, recovery := true, main := some main }

def starterLeader (main : Ability) : CardDef :=
  { demoLeader main with revision := "starter-preview", life := some 20 }

def n001 := demoLeader ⟨0, 1, .unmarked, .boost 3⟩
def st01001 := starterLeader ⟨0, 1, .once, .boost 3⟩

def n007 : CardDef :=
  { revision := "demo-2026-12", kind := .character,
    offense := some ⟨2, 8⟩, hasteAt := some 10 }

end NarutoCard.Cards
