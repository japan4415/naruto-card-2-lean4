import NarutoCard.Core.Piles

open NarutoCard

example : drawOne ⟨[1, 2], [3]⟩ = some ⟨[2], [1, 3]⟩ := rfl
example : drawOne ⟨[], [3]⟩ = none := rfl
example : drawOne ⟨[1], [2]⟩ = some ⟨[], [1, 2]⟩ := rfl
example : ¬ Draw (⟨[1, 2], []⟩ : Piles Nat) () ⟨[1], [2]⟩ := by
  intro h
  cases h
