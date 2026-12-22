module

public import NarutoCard.Model.Attack
public import NarutoCard.Model.Catalog

@[expose] public section

namespace NarutoCard

structure Reply where
  card : CardId
  cost : List CardId
  targets : List CardId := []
  against : Option Nat := none
  deriving DecidableEq, Repr

/-- Serial numbers identify activations within this window only. -/
structure Activation where
  serial : Nat
  reply : Reply
  refs : List Reference
  ops : List Op
  negated : Bool := false
  deriving DecidableEq, Repr

structure Queue where
  attack : Option Attack
  pending : List Activation
  deriving DecidableEq, Repr

structure Window where
  attack : Option Attack
  priority : Seat
  passed : Bool := false
  pending : List Activation := []
  deriving DecidableEq, Repr

def Window.after (w : Window) (a : Activation) : Window :=
  { w with priority := w.priority.other, passed := false, pending := a :: w.pending }

theorem Window.after_priority (w : Window) (a : Activation) :
    (w.after a).priority = w.priority.other ∧ (w.after a).passed = false := ⟨rfl, rfl⟩

end NarutoCard
