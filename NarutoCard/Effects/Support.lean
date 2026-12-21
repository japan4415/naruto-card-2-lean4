import NarutoCard.Model.Window
import NarutoCard.Rules.Attack

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board}

def setSupport (e : Edit cfg b) (p : Seat) (c : CardId) : Plan (Edit cfg b) := do
  let _ ← Plan.need (c ∈ (e.board p).zones .hand) "not in hand"
  let _ ← Plan.printed ((cfg.card c).bind CardDef.support) "support text"
  if cfg.edition != .demo then return ← .question "support capacity"
  e.move p .hand .support c

def rested (e : Edit cfg b) (c : CardId) : Bool :=
  ((e.board c.owner).zones .field).contains c && (e.read c).orientation == .rested

def checkTargets (e : Edit cfg b) (w : Window) (a : Reply) : Targets → Plan Unit
  | .none => do
    let _ ← Plan.need (a.targets = [] ∧ a.against = none) "unexpected targets"
  | .rested maxCount => do
    let _ ← Plan.need (a.against = none ∧ a.targets.Nodup ∧ a.targets.length ≤ maxCount ∧
      ∀ c ∈ a.targets, e.rested c = true) "rested character targets"
  | .character allowEX => do
    let [c] := a.targets | Plan.deny "one character required"
    let _ ← Plan.need (a.against = none ∧ c ∈ (e.board c.owner).zones .field ∧
      (allowEX = true ∨ cfg.isKind c .character = true)) "character type"
  | .opponentSupport => do
    let some serial := a.against | Plan.deny "activation required"
    let _ ← Plan.need (a.targets = [] ∧ w.pending.head?.any (fun x =>
      x.serial == serial && x.reply.card.owner != w.priority && !x.negated) = true)
      "opposing activation"

def respond (e : Edit cfg b) (t : Turn) (w : Window) (a : Reply) :
    Plan (Edit cfg b × Window) := do
  let p := w.priority
  let c := a.card
  let _ ← Plan.need (c.owner = p ∧ w.pending.all (fun x => x.reply.card != c) = true)
    "unavailable support"
  let s ← Plan.printed ((cfg.card c).bind CardDef.support) "support text"
  let allowed := match s.timing with
    | .defending => w.attack.isSome && p != t.actor
    | .ownMain => w.attack.isNone && p == t.actor
    | .quick => true
    | .response => !w.pending.isEmpty
  let _ ← Plan.need (allowed = true) "support timing"
  let f ← if c ∈ (e.board p).zones .support then pure e else do
    let _ ← Plan.need (p = t.actor ∧ c ∈ (e.board p).zones .hand) "must be set"
    if ((e.board p).zones .support).length ≥ 5 then
      return ← .question "immediate use with full support area"
    e.setSupport p c
  e.checkTargets w a s.targets
  let paid ← f.pay p s.cost a.cost
  return (paid, w.after ⟨w.pending.length, a, a.targets.map e.ref, s.ops, false⟩)

end NarutoCard.Edit
