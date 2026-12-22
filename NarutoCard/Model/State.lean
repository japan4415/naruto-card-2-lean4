module

public import NarutoCard.Model.Board
public import NarutoCard.Model.Window

@[expose] public section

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

def Targets.shape (r : Reply) : Targets → Bool
  | .none => r.targets.isEmpty && r.against.isNone
  | .character _ => r.targets.length == 1 && r.against.isNone
  | .rested limit => r.targets.length ≤ limit && r.against.isNone
  | .opponentSupport => r.targets.isEmpty && r.against.isSome

/-- The recorded operation list is taken from the selected card revision.
    References keep their original incarnations while targets may move. -/
def Activation.recorded (cfg : Config) (a : Activation) : Prop :=
  let r := a.reply
  ((cfg.card r.card).bind CardDef.support).any
    (fun s => s.ops == a.ops && s.cost == r.cost.length && s.targets.shape r) = true ∧
    r.cost.Nodup ∧ (∀ c ∈ r.cost, c ∈ (cfg.roster r.card.owner).chakra) ∧
    a.refs.map Reference.id = r.targets ∧ r.targets.Nodup

instance (cfg : Config) (a : Activation) : Decidable (a.recorded cfg) := by
  unfold Activation.recorded
  dsimp only
  infer_instance

/-- In the current operation set only the resolving support can leave
    its slot or be refunded. Its record is then removed from the queue. -/
def Activation.committed (b : Board) (a : Activation) : Bool :=
  let s := b a.reply.card.owner
  (s.zones .support).contains a.reply.card &&
    a.reply.cost.all (fun c => s.chakra.face c == some .down)

def Control.activations : Control → List Activation
  | .window w => w.pending
  | .resolving a q => a :: q.pending
  | .choose _ (.inspect q) => q.pending
  | _ => []

def Control.valid (cfg : Config) (t : Turn) (b : Board) (c : Control) : Bool :=
  c.aligned t b && c.ids.all (fun id => (cfg.roster id.owner).all.contains id) &&
    c.activations.all (fun a => decide (a.recorded cfg)) &&
    decide (c.activations.map (fun a => a.reply.card)).Nodup &&
    decide (c.activations.flatMap (fun a => a.reply.cost)).Nodup &&
    c.activations.all (Activation.committed b)

theorem Control.valid_spec {cfg : Config} {t : Turn} {b : Board} {c : Control} :
    c.valid cfg t b = true ↔ c.aligned t b = true ∧
      c.ids.all (fun id => (cfg.roster id.owner).all.contains id) = true ∧
      c.activations.all (fun a => decide (a.recorded cfg)) = true ∧
      (c.activations.map (fun a => a.reply.card)).Nodup ∧
      (c.activations.flatMap (fun a => a.reply.cost)).Nodup ∧
      c.activations.all (Activation.committed b) = true := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

def WellFormed (cfg : Config) (s : GameState) :=
  Board.OK cfg s.board ∧ s.control.valid cfg s.turn s.board = true

theorem WellFormed.activation {cfg : Config} {s : GameState} {a : Activation}
    (wf : WellFormed cfg s) (mem : a ∈ s.control.activations) :
    a.recorded cfg :=
  of_decide_eq_true (List.all_eq_true.mp (Control.valid_spec.mp wf.2).2.2.1 a mem)

theorem WellFormed.committed {cfg : Config} {s : GameState} {a : Activation}
    (wf : WellFormed cfg s) (mem : a ∈ s.control.activations) :
    a.reply.card ∈ (s.board a.reply.card.owner).zones .support ∧
    ∀ c ∈ a.reply.cost, (s.board a.reply.card.owner).chakra.face c = some .down := by
  have checked := List.all_eq_true.mp (Control.valid_spec.mp wf.2).2.2.2.2.2 a mem
  simpa [Activation.committed] using checked

theorem Activation.recorded.text {cfg : Config} {a : Activation} (h : a.recorded cfg) :
    ∃ ability, (cfg.card a.reply.card).bind CardDef.support = some ability ∧
      ability.ops = a.ops ∧ ability.cost = a.reply.cost.length ∧
      ability.targets.shape a.reply = true := by
  have text := h.1
  cases card : (cfg.card a.reply.card).bind CardDef.support with
  | none => simp [card] at text
  | some d => exact ⟨d, rfl, by simpa [card, and_assoc] using text⟩

theorem WellFormed.reference {cfg : Config} {s : GameState} {id : CardId}
    (wf : WellFormed cfg s) (mem : id ∈ s.control.ids) :
    id ∈ (cfg.roster id.owner).all ∧ ∃ d, cfg.card id = some d := by
  have ids := (Control.valid_spec.mp wf.2).2.1
  have known := List.contains_iff_mem.mp (List.all_eq_true.mp ids id mem)
  exact ⟨known, (wf.1 id.owner).1.defined known⟩

theorem WellFormed.choice_nonempty {cfg : Config} {s : GameState}
    (wf : WellFormed cfg s) {p : Seat} {dest : Destination}
    (h : s.control = .choose p (.hand dest)) : (s.board p).zones .hand ≠ [] := by
  have valid := (Control.valid_spec.mp wf.2).1
  rw [h] at valid
  simp [Control.aligned] at valid
  exact valid.2

end NarutoCard
