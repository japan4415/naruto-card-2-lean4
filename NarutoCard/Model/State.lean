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

/-- Pending references are not extra inventory. A target may leave the
    field while an effect is pending, but its ID must remain registered. -/
def Attack.ids (a : Attack) := [a.source.id, a.target.id]

def Activation.ids (a : Activation) :=
  a.reply.card :: (a.reply.cost ++ a.reply.targets ++ a.refs.map Reference.id)

def Queue.ids (q : Queue) :=
  q.attack.toList.flatMap Attack.ids ++ q.pending.flatMap Activation.ids

def Control.ids : Control → List CardId
  | .declared a | .combat a => a.ids
  | .window w => (Queue.mk w.attack w.pending).ids
  | .resolving a q => a.ids ++ q.ids
  | .choose _ (.inspect q) => q.ids
  | .choose _ (.twin c) => [c]
  | .choose .. | .phase _ | .won _ => []

def Control.valid (cfg : Config) (t : Turn) (b : Board) (c : Control) : Bool :=
  c.aligned t b && c.ids.all (fun id => (cfg.roster id.owner).all.contains id)

def WellFormed (cfg : Config) (s : GameState) :=
  Board.OK cfg s.board ∧ s.control.valid cfg s.turn s.board = true

theorem WellFormed.reference {cfg : Config} {s : GameState} {id : CardId}
    (wf : WellFormed cfg s) (mem : id ∈ s.control.ids) :
    id ∈ (cfg.roster id.owner).all ∧ ∃ d, cfg.card id = some d := by
  have ids := (Bool.and_eq_true _ _ |>.mp wf.2).2
  have known := List.contains_iff_mem.mp (List.all_eq_true.mp ids id mem)
  exact ⟨known, (wf.1 id.owner).1.defined known⟩

theorem WellFormed.choice_nonempty {cfg : Config} {s : GameState}
    (wf : WellFormed cfg s) {p : Seat} {dest : Destination}
    (h : s.control = .choose p (.hand dest)) : (s.board p).zones .hand ≠ [] := by
  have valid := (Bool.and_eq_true _ _ |>.mp wf.2).1
  rw [h] at valid
  simp [Control.aligned] at valid
  exact valid.2

end NarutoCard
