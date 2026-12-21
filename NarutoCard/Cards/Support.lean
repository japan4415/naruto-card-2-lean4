import NarutoCard.Model.Catalog

namespace NarutoCard.Cards

/-- December demo support clauses only. Research §4. -/
def supportCard (s : Support) : CardDef :=
  { revision := "demo-2026-12", kind := .character, support := some s }

def n006 := supportCard ⟨.defending, 2, .rested 2, [.koRested]⟩
def n008 := supportCard ⟨.defending, 1, .none, [.deploy, .stop]⟩
def n016 := supportCard ⟨.response, 1, .opponentSupport, [.negate, .lose 1]⟩
def n018 := supportCard ⟨.defending, 1, .none, [.deploy, .heal 2]⟩

end NarutoCard.Cards
