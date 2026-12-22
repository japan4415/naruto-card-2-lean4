module

public import NarutoCard.Model.Catalog

@[expose] public section

namespace NarutoCard.Cards

/-- December demo only, not the summer text attributed to N-014. -/
def n003 : CardDef :=
  { revision := "demo-2026-12", kind := .ex, hasteAt := some 0, ex := some ⟨10, .twin⟩ }
def n014 : CardDef :=
  { revision := "demo-2026-12", kind := .ex, hasteAt := some 0, ex := some ⟨0, .block⟩ }

end NarutoCard.Cards
