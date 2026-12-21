import NarutoCard.Model.Board
import NarutoCard.Model.Window

namespace NarutoCard

inductive Outcome (α : Type) where
  | ok (value : α)
  | illegal (reason : String)
  | unresolved (question : String)
  | unsupported (feature : String)
  deriving Repr, DecidableEq

inductive Request where
  | hand (destination : Destination)
  | twin (source : CardId)
  | block (turnNumber : Nat)
  deriving DecidableEq, Repr

inductive Control where
  | phase (phase : Phase)
  | choose (player : Seat) (request : Request)
  | declared (attack : Attack)
  | window (responses : Window)
  | resolving (current : Activation) (remaining : Queue)
  | combat (attack : Attack)
  | won (winner : Seat)
  deriving DecidableEq, Repr

structure GameState where
  board : Board
  turn : Turn
  control : Control

/-- The control tag carries its own phase or winner. No independent
    pending-input slot can survive a transition to a terminal tag. -/
def WellFormed (cfg : Config) (s : GameState) := Board.OK cfg s.board

end NarutoCard
