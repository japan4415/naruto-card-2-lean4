module

public import NarutoCard.Model.Zones

@[expose] public section

namespace NarutoCard

inductive Orientation where
  | active | rested
  deriving DecidableEq, Repr

inductive Face where
  | up | down
  deriving DecidableEq, Repr

/-- The fixed slots are counted once. Only references to them are flipped. -/
structure Chakra where
  slots : List CardId
  spent : List CardId := []
  deriving DecidableEq, Repr

namespace Chakra

def Valid (s : Chakra) : Prop :=
  s.slots.Nodup ∧ s.spent.Nodup ∧ s.spent ⊆ s.slots

def face (s : Chakra) (c : CardId) : Option Face :=
  if c ∈ s.slots then some (if c ∈ s.spent then .down else .up) else none

def available (s : Chakra) := s.slots.length - s.spent.length
def recover (s : Chakra) : Chakra := { s with spent := [] }

def CanPay (s : Chakra) (cost : Nat) (picks : List CardId) : Prop :=
  picks.length = cost ∧ picks.Nodup ∧ ∀ c ∈ picks, s.face c = some .up

instance (s : Chakra) (cost : Nat) (picks : List CardId) :
    Decidable (s.CanPay cost picks) := by unfold CanPay; infer_instance

def payChakra (s : Chakra) (cost : Nat) (picks : List CardId) : Option Chakra :=
  if s.CanPay cost picks then some { s with spent := picks ++ s.spent } else none

variable {s t : Chakra} {cost : Nat} {picks : List CardId}

theorem pay_spec : s.payChakra cost picks = some t ↔
    s.CanPay cost picks ∧ t.slots = s.slots ∧ t.spent = picks ++ s.spent := by
  unfold payChakra
  split
  · next h => cases t; simp [h, eq_comm]
  · next h => simp [h]

theorem up_iff {c : CardId} :
    s.face c = some .up ↔ c ∈ s.slots ∧ c ∉ s.spent := by
  unfold face
  split <;> simp_all

theorem pay_valid (hs : s.Valid) (h : s.payChakra cost picks = some t) : t.Valid := by
  obtain ⟨⟨_, nd, up⟩, slots, spent⟩ := pay_spec.mp h
  unfold Valid
  rw [slots, spent]
  refine ⟨hs.1, List.nodup_append.mpr ⟨nd, hs.2.1, ?_⟩, ?_⟩
  · rintro c hc _ hb rfl
    exact (up_iff.mp (up _ hc)).2 hb
  · intro c hc
    exact (List.mem_append.mp hc).elim (fun m => (up_iff.mp (up c m)).1) (fun m => hs.2.2 m)

theorem pay_count (hs : s.Valid) (h : s.payChakra cost picks = some t) :
    t.available + cost = s.available := by
  have bound := (pay_valid hs h).2.1.length_le_of_subset (pay_valid hs h).2.2
  obtain ⟨hp, slots, spent⟩ := pay_spec.mp h
  unfold available
  rw [slots, spent, List.length_append, hp.1] at bound ⊢
  omega

theorem pay_faces (h : s.payChakra cost picks = some t) (c : CardId) :
    t.face c = if c ∈ picks then some .down else s.face c := by
  obtain ⟨hp, slots, spent⟩ := pay_spec.mp h
  by_cases mem : c ∈ picks
  · simp [face, slots, spent, mem, (up_iff.mp (hp.2.2 c mem)).1]
  · simp [face, slots, spent, mem]

theorem recover_all (s : Chakra) : s.recover.available = s.slots.length := by
  simp [available, recover]

end Chakra
end NarutoCard
