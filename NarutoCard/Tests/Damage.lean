import NarutoCard.Rules.Damage

open NarutoCard

private def attacker : Offense := ⟨2, 8⟩

example : damage (attacker.boost 3) .leader = 2 := by decide
example : damage (attacker.boost 3) .character = 11 := by decide
example : remaining 7 3 = 4 := by decide
example : remaining 7 (3 + 4) = 0 := by decide
example : remaining 7 (3 + 5) = 0 := by decide
example : remaining 7 0 = 7 := by decide
