import NarutoCard.Rules.Chakra
import NarutoCard.Rules.Deck
import NarutoCard.Rules.Turn

namespace NarutoCard

structure Status where
  orientation : Orientation := .active
  entered : Nat := 0
  incarnation : Nat := 0
  wounds : Nat := 0
  bonus : Nat := 0
  doubled : Bool := false
  blockedTurn : Option Nat := none
  muted : Bool := false
  used : List EffectId := []
  deriving DecidableEq, Repr

structure Info where
  life : Nat
  status : CardId → Status := fun _ => {}
  reveals : List CardId := []

def Info.modify (i : Info) (c : CardId) (f : Status → Status) : Info :=
  { i with status := fun j => if j = c then f (i.status c) else i.status j }

@[simp] theorem Info.modified (i : Info) (c : CardId) (f : Status → Status) :
    (i.modify c f).status c = f (i.status c) := ite_eq_left rfl

theorem Info.unchanged (i : Info) {c j : CardId} (h : j ≠ c) (f : Status → Status) :
    (i.modify c f).status j = i.status j := ite_eq_right h

/-- Leader and summon are immutable slots in the roster. -/
structure PlayerState where
  zones : Zones
  chakra : Chakra
  info : Info

abbrev Board := Seat → PlayerState

def Board.set (b : Board) (p : Seat) (s : PlayerState) : Board :=
  fun q => if q = p then s else b q

def Edition.limit (e : Edition) (n : Nat) : Prop :=
  e = .demo → n ≤ 5

def PlayerState.OK (cfg : Config) (p : Seat) (s : PlayerState) : Prop :=
  LegalDeck cfg p ∧ s.zones.ids.Perm (cfg.roster p).deck ∧
  s.chakra.slots = (cfg.roster p).chakra ∧ s.chakra.Valid ∧
  cfg.edition.limit (s.zones .support).length

def Board.OK (cfg : Config) (b : Board) := ∀ p, (b p).OK cfg p

def Board.inventory (cfg : Config) (b : Board) (p : Seat) :=
  (cfg.roster p).leader :: (cfg.roster p).summon :: ((b p).chakra.slots ++ (b p).zones.ids)

variable {cfg : Config} {b : Board} {p : Seat} {s : PlayerState}

theorem Board.OK.set (hb : Board.OK cfg b) (hs : s.OK cfg p) :
    Board.OK cfg (Board.set b p s) := by
  intro q
  unfold Board.set
  split
  · subst q; exact hs
  · exact hb q

theorem PlayerState.OK.info (h : s.OK cfg p) (i : Info) :
    ({ s with info := i } : PlayerState).OK cfg p := h

theorem PlayerState.OK.chakra (h : s.OK cfg p) {c : Chakra}
    (slots : c.slots = s.chakra.slots) (valid : c.Valid) :
    ({ s with chakra := c } : PlayerState).OK cfg p :=
  ⟨h.1, h.2.1, slots.trans h.2.2.1, valid, h.2.2.2.2⟩

theorem PlayerState.OK.zones (h : s.OK cfg p) {z : Zones}
    (perm : z.ids.Perm s.zones.ids) (bound : cfg.edition.limit (z .support).length) :
    ({ s with zones := z } : PlayerState).OK cfg p :=
  ⟨h.1, perm.trans h.2.1, h.2.2.1, h.2.2.2.1, bound⟩

theorem Board.OK.inventory (hb : Board.OK cfg b) (q : Seat) :
    (Board.inventory cfg b q).Perm (cfg.roster q).all := by
  unfold Board.inventory Roster.all
  rw [(hb q).2.2.1]
  exact .cons _ (.cons _ ((hb q).2.1.append_left _))

theorem Board.OK.unique (hb : Board.OK cfg b) :
    (Board.inventory cfg b .first ++ Board.inventory cfg b .second).Nodup :=
  ((hb.inventory .first).append (hb.inventory .second)).symm.nodup
    (registered_nodup (hb .first).1 (hb .second).1)

theorem PlayerState.OK.mobile (h : s.OK cfg p) {k : Zone} {id : CardId}
    (mem : id ∈ s.zones k) :
    id.owner = p ∧ cfg.compatible (cfg.roster p).leader id = true := by
  have deck := h.2.1.subset (List.mem_flatMap.mpr ⟨k, Zones.mem_order k, mem⟩)
  exact ⟨h.1.2.1 id (by simp [Roster.all, deck]), (h.1.2.2.2.2.2.2.2 id deck).1⟩

end NarutoCard
