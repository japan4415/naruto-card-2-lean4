module

public import NarutoCard.Model.Board

@[expose] public section

namespace NarutoCard

structure Deal where
  initial : List CardId
  redraw : Option (List CardId) := none
  deriving DecidableEq, Repr

namespace Deal

def order (d : Deal) := d.redraw.getD d.initial

def Valid (r : Schedule) (xs : List CardId) (d : Deal) : Prop :=
  d.initial.Perm xs ∧ r.hand ≤ xs.length ∧
    (d.redraw.isSome → r.redraw = true) ∧ d.order.Perm d.initial

instance (r : Schedule) (xs : List CardId) (d : Deal) :
    Decidable (d.Valid r xs) := by unfold Valid; infer_instance

def zones (d : Deal) (n : Nat) : Zones
  | .deck => d.order.drop n
  | .hand => d.order.take n
  | _ => []

def player (d : Deal) (roster : Roster) (r : Schedule) (life : Nat) : PlayerState :=
  ⟨d.zones r.hand, ⟨roster.chakra, []⟩, { life := life }⟩

variable {d : Deal} {r : Schedule} {xs : List CardId}

theorem Valid.perm (h : d.Valid r xs) : (d.zones r.hand).ids.Perm xs := by
  have e : (d.zones r.hand).ids = d.order.drop r.hand ++ d.order.take r.hand := by
    simp [Zones.ids, Zones.order, zones]
  rw [e]
  refine List.perm_append_comm.trans ?_
  rw [List.take_append_drop]
  exact h.2.2.2.trans h.1

theorem Valid.sizes (h : d.Valid r xs) :
    (d.zones r.hand .hand).length = r.hand ∧
    (d.zones r.hand .deck).length = xs.length - r.hand := by
  simp [zones, (h.2.2.2.trans h.1).length_eq, Nat.min_eq_left h.2.1]

theorem Valid.player_ok {cfg : Config} {p : Seat} (legal : LegalDeck cfg p)
    (h : d.Valid r (cfg.roster p).deck) (life : Nat) :
    (d.player (cfg.roster p) r life).OK cfg p := by
  have nd := (List.nodup_append.mp
    (List.nodup_cons.mp (List.nodup_cons.mp legal.1).2).2).1
  exact ⟨legal, h.perm, rfl, ⟨nd, .nil, List.nil_subset _⟩,
    fun _ => Nat.zero_le _, fun _ h => nomatch h⟩

end Deal
end NarutoCard
