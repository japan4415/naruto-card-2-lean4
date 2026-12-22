module

public import NarutoCard.Model.Zones

@[expose] public section

namespace NarutoCard

structure Reference where
  id : CardId
  incarnation : Nat
  deriving DecidableEq, Repr

structure Attack where
  source : Reference
  target : Reference
  usedHaste : Bool
  stopped : Bool := false
  deriving DecidableEq, Repr

end NarutoCard
