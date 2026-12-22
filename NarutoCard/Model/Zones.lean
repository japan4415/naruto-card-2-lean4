module

public import Std

@[expose] public section

namespace NarutoCard

inductive Seat where
  | first | second
  deriving DecidableEq, Repr

def Seat.other : Seat → Seat
  | .first => .second
  | .second => .first

@[simp] theorem Seat.other_other (p : Seat) : p.other.other = p := by cases p <;> rfl

/-- Local serials may coincide across players. They never encode a card number. -/
structure CardId where
  owner : Seat
  serial : Nat
  deriving DecidableEq, Repr

inductive Zone where
  | deck | hand | field | support | trash | exile
  deriving DecidableEq, Repr

/-- Only mobile cards. Leader, summon and chakra slots belong to the fixed inventory. -/
abbrev Zones := Zone → List CardId

namespace Zones

def order : List Zone := [.deck, .hand, .field, .support, .trash, .exile]

theorem order_nodup : order.Nodup := by decide
theorem mem_order (k : Zone) : k ∈ order := by cases k <;> decide

def ids (z : Zones) : List CardId := order.flatMap z

def put (z : Zones) (k : Zone) (xs : List CardId) : Zones :=
  fun j => if j = k then xs else z j

@[simp] theorem put_same (z : Zones) (k : Zone) (xs : List CardId) :
    put z k xs k = xs := ite_eq_left rfl

theorem put_other {k j : Zone} (h : j ≠ k) (z : Zones) (xs : List CardId) :
    put z k xs j = z j := ite_eq_right h

private theorem focus (z : Zones) (k : Zone) :
    (ids z).Perm (z k ++ (order.erase k).flatMap z) :=
  (List.perm_cons_erase (mem_order k)).flatMap_right z

private theorem focus_put (z : Zones) (k : Zone) (xs : List CardId) :
    (ids (put z k xs)).Perm (xs ++ (order.erase k).flatMap z) := by
  have he : (order.erase k).flatMap (put z k xs) = (order.erase k).flatMap z := by
    cases k <;> rfl
  simpa only [put_same, he] using focus (put z k xs) k

/-- Remove one occurrence, leaving all other cards in relative order. -/
def transfer (z : Zones) (src dst : Zone) (c : CardId) : Zones :=
  fun k => if k = dst then c :: z dst
           else if k = src then (z src).erase c else z k

-- Branch before reading a zone, so a chain of moves reads only one
-- predecessor per lookup. The two-update expression is definitionally equal.
theorem transfer_eq (z : Zones) (src dst : Zone) (c : CardId) :
    transfer z src dst c = put (put z src ((z src).erase c)) dst (c :: z dst) := rfl

variable {z w : Zones} {src dst : Zone} {c : CardId}

def move (z : Zones) (src dst : Zone) (c : CardId) : Option Zones :=
  if src ≠ dst ∧ c ∈ z src then some (transfer z src dst c) else none

theorem move_spec : move z src dst c = some w ↔
    src ≠ dst ∧ c ∈ z src ∧
    w src = (z src).erase c ∧ w dst = c :: z dst ∧
    ∀ j, j ≠ src → j ≠ dst → w j = z j := by
  constructor
  · unfold move
    split
    · next h =>
      intro e
      obtain rfl := Option.some.inj e
      exact ⟨h.1, h.2, by rw [transfer_eq, put_other h.1, put_same],
        by rw [transfer_eq, put_same], fun j a b => by rw [transfer_eq, put_other b, put_other a]⟩
    · simp
  · rintro ⟨ne, mem, a, b, rest⟩
    rw [move, ite_eq_left ⟨ne, mem⟩]
    congr 1
    funext j
    by_cases h : j = dst
    · subst j; rw [transfer_eq, put_same, b]
    · rw [transfer_eq, put_other h]
      by_cases e : j = src
      · subst j; rw [put_same, a]
      · rw [put_other e, rest j e h]

theorem move_perm (h : move z src dst c = some w) : (ids w).Perm (ids z) := by
  unfold move at h
  split at h
  · next valid =>
    obtain rfl := Option.some.inj h
    let mid := put z src ((z src).erase c)
    have remove : (ids z).Perm (c :: ids mid) := by
      refine (focus z src).trans ?_
      exact ((List.perm_cons_erase valid.2).append_right _).trans
        (.cons _ (focus_put z src _).symm)
    have same : mid dst = z dst := put_other (Ne.symm valid.1) _ _
    refine (focus_put mid dst (c :: z dst)).trans (.trans ?_ remove.symm)
    exact .cons c (by rw [← same]; exact (focus mid dst).symm)
  · contradiction

theorem move_leaves_source (h : move z src dst c = some w)
    (unique : (ids z).Nodup) : c ∉ w src := by
  rw [(move_spec.mp h).2.2.1]
  exact (List.nodup_append.mp ((focus z src).nodup unique)).1.not_mem_erase

def shuffle (z : Zones) (xs : List CardId) : Option Zones :=
  if xs.Perm (z .deck) then some (put z .deck xs) else none

theorem shuffle_spec {xs : List CardId} : shuffle z xs = some w ↔
    xs.Perm (z .deck) ∧ w .deck = xs ∧ ∀ j, j ≠ .deck → w j = z j := by
  constructor
  · unfold shuffle
    split
    · next h =>
      intro e
      obtain rfl := Option.some.inj e
      exact ⟨h, put_same .., fun _ ne => put_other ne _ _⟩
    · simp
  · rintro ⟨hp, hd, rest⟩
    rw [shuffle, ite_eq_left hp]
    congr 1
    funext j
    by_cases e : j = .deck
    · subst j; rw [put_same, hd]
    · rw [put_other e, rest j e]

theorem shuffle_perm {xs : List CardId} (h : shuffle z xs = some w) :
    (ids w).Perm (ids z) := by
  unfold shuffle at h
  split at h
  · next hp =>
    obtain rfl := Option.some.inj h
    exact (focus_put z .deck xs).trans ((hp.append_right _).trans (focus z .deck).symm)
  · contradiction

end Zones
end NarutoCard
