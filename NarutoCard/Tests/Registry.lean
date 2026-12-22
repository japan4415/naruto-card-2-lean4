import NarutoCard.Cards.Practice

open NarutoCard NarutoCard.Cards

example : (lookup "N-007").bind CardDef.hp = some 8 := by decide
example : (lookup "N-019").bind CardDef.offense = some ⟨3, 7⟩ := by decide
example : (lookup "N-009").bind CardDef.support = n016.support := by decide
example : (lookup "N-017").bind CardDef.support = n006.support := by decide
-- The same printed name may have different attributes and traits.
example : (lookup "N-014").map CardDef.attributes = some ["火", "雷"] := by decide
example : (lookup "N-015").map CardDef.attributes = some ["雷"] := by decide
example : (lookup "N-013").map CardDef.traits = some ["うちは一族", "暁"] := by decide
#guard (["N-001", "N-012"] ++ Practice.numbers .first ++ Practice.numbers .second).all fun no =>
  match lookup no with
  | some d => d.printedName.isSome && !d.attributes.isEmpty && !d.traits.isEmpty
  | none => false

example : omissions ["N-001", "N-011", "SP-001", "not listed"] =
    ["N-011", "not listed"] := by decide
