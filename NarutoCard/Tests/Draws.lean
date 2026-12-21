import NarutoCard.Core.Draws

open NarutoCard

example : Run Draw (⟨[1, 2], [3]⟩ : Piles Nat) [(), ()] ⟨[], [2, 1, 3]⟩ :=
  .cons (.top 1 [2] [3]) (.cons (.top 2 [] [1, 3]) (.nil _))

example : ¬ ∃ t, Run Draw (⟨[1, 2], [3]⟩ : Piles Nat) [(), (), ()] t := by
  rw [draws_possible_iff]
  decide

example : ∃ t, Run Draw (⟨[], []⟩ : Piles Nat) [] t := ⟨_, .nil _⟩
