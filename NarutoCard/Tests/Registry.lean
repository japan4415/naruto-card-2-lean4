import NarutoCard.Cards.Registry

open NarutoCard NarutoCard.Cards

example : (lookup "N-007").bind CardDef.hp = some 8 := by decide
example : (lookup "N-019").bind CardDef.offense = some ⟨3, 7⟩ := by decide
example : (lookup "N-009").bind CardDef.support = n016.support := by decide
example : (lookup "N-017").bind CardDef.support = n006.support := by decide
example : omissions ["N-001", "N-011", "SP-001", "not listed"] =
    ["N-011", "not listed"] := by decide
