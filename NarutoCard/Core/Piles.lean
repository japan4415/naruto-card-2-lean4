module

public import Std

@[expose] public section

namespace NarutoCard
variable {α : Type}

/-- The deck head is the next card drawn. The hand stores newest draws first. -/
structure Piles (α : Type) where
  deck : List α
  hand : List α

def drawOne : Piles α → Option (Piles α)
  | ⟨[], _⟩ => none
  | ⟨x :: xs, ys⟩ => some ⟨xs, x :: ys⟩

inductive Draw : Piles α → Unit → Piles α → Prop where
  | top (x : α) (xs ys : List α) : Draw ⟨x :: xs, ys⟩ () ⟨xs, x :: ys⟩

theorem drawOne_iff {s t : Piles α} {i : Unit} :
    drawOne s = some t ↔ Draw s i t := by
  constructor
  · intro h
    rcases s with ⟨deck, hand⟩
    cases deck with
    | nil => simp [drawOne] at h
    | cons x xs =>
      simp [drawOne] at h
      subst t
      exact .top x xs hand
  · intro h
    cases h
    rfl

@[simp] theorem drawOne_none_iff (s : Piles α) :
    drawOne s = none ↔ s.deck = [] := by
  rcases s with ⟨deck, hand⟩
  cases deck <;> simp [drawOne]

theorem drawOne_perm {s t : Piles α} (h : drawOne s = some t) :
    (t.deck ++ t.hand).Perm (s.deck ++ s.hand) := by
  cases (drawOne_iff (i := ())).mp h
  exact List.perm_middle

theorem drawOne_nodup {s t : Piles α} (h : drawOne s = some t)
    (hs : (s.deck ++ s.hand).Nodup) : (t.deck ++ t.hand).Nodup :=
  (drawOne_perm h).nodup_iff.mpr hs

end NarutoCard
