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
  | named (name : String)
  | block (turnNumber : Nat)
  | conditionalBlock (trait : String)
  | inspect (resume : Queue)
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

def Attack.aligned (a : Attack) (t : Turn) : Bool :=
  a.source.id.owner == t.actor && a.target.id.owner == t.actor.other

/-- The tag fixes the phase, pending work and input kind. Only the active
    player makes a main/entry choice. Priority is independent during cut-ins. -/
def Control.aligned (t : Turn) (b : Board) : Control → Bool
  | .choose p (.hand _) => p == t.actor && !((b p).zones .hand).isEmpty
  | .choose p (.inspect q) => !((b p).zones .deck).isEmpty &&
      q.attack.all (fun a => a.aligned t) &&
      decide (q.pending.map Activation.serial).Nodup
  | .choose p _ => p == t.actor
  | .declared a | .combat a => a.aligned t
  | .window w => w.attack.all (fun a => a.aligned t) &&
      (w.attack.isSome || !w.pending.isEmpty) &&
      decide (w.pending.map Activation.serial).Nodup
  | .resolving a q => q.attack.all (fun x => x.aligned t) &&
      decide (a.serial :: q.pending.map Activation.serial).Nodup
  | .phase _ | .won _ => true

def WellFormed (cfg : Config) (s : GameState) :=
  Board.OK cfg s.board ∧ s.control.aligned s.turn s.board = true

theorem WellFormed.choice_nonempty {cfg : Config} {s : GameState}
    (wf : WellFormed cfg s) {p : Seat} {dest : Destination}
    (h : s.control = .choose p (.hand dest)) : (s.board p).zones .hand ≠ [] := by
  have valid := wf.2
  rw [h] at valid
  simp [Control.aligned] at valid
  exact valid.2

end NarutoCard
