import NarutoCard.Rules.Chakra

open NarutoCard
private def c (n : Nat) : CardId := ⟨.first, n⟩
private def pool : Chakra := ⟨[c 0, c 1, c 2, c 3, c 4], []⟩
private def paid := pool.payChakra 3 [c 2, c 0, c 4]

example : paid.map Chakra.available = some 2 := by decide
example : paid.map (fun s => s.recover.available) = some 5 := by decide
example : paid.bind (fun s => s.payChakra 2 [c 1, c 2]) = none := by decide
example : pool.payChakra 2 [c 0, c 0] = none := by decide
example : pool.payChakra 2 [c 0] = none := by decide
example : pool.payChakra 1 [⟨.second, 0⟩] = none := by decide
example : pool.payChakra 0 [] = some pool := by decide
