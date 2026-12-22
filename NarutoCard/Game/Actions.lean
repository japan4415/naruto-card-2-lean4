module

public import NarutoCard.Rules.Victory
public import NarutoCard.Effects.EX

@[expose] public section

namespace NarutoCard

inductive Action where
  | summon (c : CardId)
  | recharge
  | main (ability : EffectId) (cost : List CardId) (target : Option CardId)
  | ex (c a b : CardId)
  | singleEX (c a : CardId)
  | set (c : CardId)
  | support (reply : Reply)
  | attack (src dst : CardId)
  | endMain
  | answer (selection : Answer)
  | pass
  deriving DecidableEq, Repr

inductive Input where
  | auto
  | play (player : Seat) (action : Action)
  deriving DecidableEq, Repr

namespace Edit
variable {cfg : Config} {b : Board}

def mainAction (e : Edit cfg b) (t : Turn) (action : Action) : Plan (Edit cfg b × Control) := do
  let p := t.actor
  match action with
  | .summon c =>
    let f ← e.summon t c
    return (f, f.onEntry p c)
  | .recharge => return (← e.recharge t, .phase .main)
  | .main id pay target => e.useMain t id pay target
  | .singleEX c a => e.playSingle t c a
  | .ex c a b' => e.playEX t c a b'
  | .set c => return (← e.setSupport p c, .phase .main)
  | .support a =>
    let (f, w) ← e.respond t { attack := none, priority := p } a
    return (f, .window w)
  | .attack src dst =>
    let (f, a) ← e.declare t src dst
    return (f, .declared a)
  | .endMain => return (e, .phase .endTurn)
  | _ => Plan.deny "not a main action"

def play (e : Edit cfg b) (t : Turn) (ctrl : Control) (p : Seat) (a : Action) :
    Plan (Edit cfg b × Control) := do
  let _ ← Plan.need (ctrl.player t = some p) "wrong player or automatic step"
  match ctrl, a with
  | .phase .main, act => e.mainAction t act
  | .choose who (.inspect q), .answer ans =>
    return (← e.answer t who (.inspect q) ans, q.next)
  | .choose who req, .answer ans => return (← e.answer t who req ans, .phase .main)
  | .window w, .pass => return (e, ← w.pass cfg.rulings)
  | .window w, .support reply =>
    let (f, next) ← e.respond t w reply
    return (f, .window next)
  | _, _ => Plan.deny "wrong action for pending input"

/-- Resolve a declared attack's own trigger exactly once, before priority
    passes to either player. No observed card currently uses this extension. -/
def attackEffect (e : Edit cfg b) (a : Attack) : Edit cfg b :=
  let c := a.source.id
  match (cfg.card c).bind CardDef.onAttack with
  | none => e
  | some (.boostSelf n) => if (e.read c).muted then e else e.addPower c n

theorem attack_boost (e : Edit cfg b) (a : Attack) (n : Nat)
    (trigger : (cfg.card a.source.id).bind CardDef.onAttack = some (.boostSelf n))
    (enabled : (e.read a.source.id).muted = false) :
    (e.attackEffect a).read a.source.id =
      { e.read a.source.id with bonus := (e.read a.source.id).bonus + n } := by
  simp [attackEffect, trigger, enabled, (e.boost_only a.source.id n).1]

/-- No response order is needed if no support is available in the
    represented card pool. -/
def openWindow (e : Edit cfg b) (t : Turn) (a : Attack) : Plan Control := do
  let p := t.actor
  if !(e.candidate t ⟨some a, .first, false, []⟩ ||
       e.candidate t ⟨some a, .second, false, []⟩) then
    return .combat a
  let defender ← Plan.known cfg.rulings.defenderFirst "first response"
  return .window { attack := some a, priority := if defender then p.other else p }

theorem no_skipped_response {e : Edit cfg b} {t : Turn} {a : Attack}
    {p : Seat} {r : Reply} {result : Edit cfg b × Window}
    (ok : (e.respond t ⟨some a, p, false, []⟩ r).eval = .ok result) :
    (e.openWindow t a).eval ≠ .ok (.combat a) := by
  have candidate := respond_candidate ok
  cases p <;> simp [openWindow, candidate, Plan.known, Bind.bind, Pure.pure] <;>
    split <;> simp [Plan.bind, Plan.eval]

def automatic (e : Edit cfg b) (t : Turn) (ctrl : Control) : Plan (Edit cfg b × Control) := do
  match ctrl with
  | .phase .refresh => return (e.refresh t.actor, .phase .draw)
  | .phase .draw =>
    let r ← Plan.known cfg.edition.schedule "draw schedule"
    return (← e.draw t.actor (r.drawCount t), .phase .main)
  | .phase .endTurn => return (e.finishTurn, .phase .refresh)
  | .declared a =>
    let f := e.attackEffect a
    return (f, ← f.openWindow t a)
  | .resolving a q =>
    let (f, rest) ← e.resolveSupport t a q
    let c := a.reply.card
    if !a.negated && ((cfg.card c).any CardDef.inspectAfterSupport) then
      if ((f.board c.owner).zones .deck).isEmpty then
        return ← .question "empty deck on inspection"
      return (f, .choose c.owner (.inspect rest))
    return (f, rest.next)
  | .combat a => return (← e.resolve a, .phase .main)
  | _ => Plan.deny "player input required"

end Edit

/-- The only change of turn occurs on leaving the end phase. -/
def GameState.afterTurn (s : GameState) :=
  match s.control with
  | .phase p => (p.advance s.turn).1
  | _ => s.turn

def GameState.actions (cfg : Config) (s : GameState) (i : Input) :
    Plan (Edit cfg s.board × Control) :=
  let e := Edit.begin cfg s.board
  match s.control, i with
  | .won _, _ => Plan.deny "game over"
  | _, .auto => e.automatic s.turn s.control
  | _, .play p a => e.play s.turn s.control p a

end NarutoCard
