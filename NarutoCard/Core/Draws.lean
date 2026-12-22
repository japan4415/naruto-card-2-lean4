module

public import NarutoCard.Core.Piles
public import NarutoCard.Core.Run

@[expose] public section

namespace NarutoCard
variable {α : Type}

theorem draws_perm {s t : Piles α} {is : List Unit}
    (run : Run Draw s is t) :
    (t.deck ++ t.hand).Perm (s.deck ++ s.hand) :=
  run_preserves (inv := fun p => (p.deck ++ p.hand).Perm (s.deck ++ s.hand))
    (fun h step => (drawOne_perm (drawOne_iff.mpr step)).trans h)
    run (.refl _)

theorem draws_nodup {s t : Piles α} {is : List Unit}
    (run : Run Draw s is t) (hs : (s.deck ++ s.hand).Nodup) :
    (t.deck ++ t.hand).Nodup :=
  (draws_perm run).nodup_iff.mpr hs

theorem draws_possible_iff (s : Piles α) (is : List Unit) :
    (∃ t, Run Draw s is t) ↔ is.length ≤ s.deck.length := by
  induction is generalizing s with
  | nil => exact ⟨fun _ => Nat.zero_le _, fun _ => ⟨s, .nil s⟩⟩
  | cons i is ih =>
    constructor
    · rintro ⟨t, run⟩
      cases run with
      | cons h tail =>
        cases h
        exact Nat.succ_le_succ ((ih _).mp ⟨t, tail⟩)
    · rcases s with ⟨deck, hand⟩
      cases deck with
      | nil => simp
      | cons x xs =>
        intro h
        obtain ⟨t, tail⟩ := (ih ⟨xs, x :: hand⟩).mpr (Nat.le_of_succ_le_succ h)
        exact ⟨t, .cons (.top x xs hand) tail⟩

theorem draws_state {s t : Piles α} {is : List Unit}
    (run : Run Draw s is t) :
    t.deck = s.deck.drop is.length ∧
    t.hand = (s.deck.take is.length).reverse ++ s.hand := by
  induction run with
  | nil => simp
  | cons step _ ih =>
    cases step
    simpa [List.append_assoc] using ih

end NarutoCard
