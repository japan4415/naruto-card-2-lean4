module

public import NarutoCard.Rules.Main
public import NarutoCard.Model.Attack

@[expose] public section

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board}

def ref (e : Edit cfg b) (c : CardId) : Reference := ⟨c, (e.read c).incarnation⟩

def present (e : Edit cfg b) (p : Seat) (c : CardId) : Bool :=
  c == (cfg.roster p).leader || ((e.board p).zones .field).contains c

def offense (e : Edit cfg b) (c : CardId) : Plan Offense := do
  let printed ← Plan.printed ((cfg.card c).bind CardDef.offense) "attacker stats"
  let u := e.read c
  if !u.doubled then return printed.boost u.bonus
  if u.bonus = 0 then return { printed with power := printed.power * 2 }
  let first ← Plan.known cfg.rulings.addBeforeDouble "power modifier order"
  let power := if first then (printed.power + u.bonus) * 2 else printed.power * 2 + u.bonus
  return { printed with power := power }

def haste (e : Edit cfg b) (c : CardId) : Plan Bool := do
  if (e.read c).muted then return ← .question "muted haste"
  let d ← Plan.printed (cfg.card c) "attacker"
  match d.hasteAt with
  | none => return false
  | some 0 => return true
  | some n => return n ≤ (← e.offense c).power

def declare (e : Edit cfg b) (t : Turn) (src dst : CardId) :
    Plan (Edit cfg b × Attack) := do
  let p := t.actor
  let _ ← Plan.need (e.present p src = true ∧ e.present p.other dst = true) "combatants"
  let _ ← Plan.need ((e.read src).orientation = .active) "attacker rested"
  let _ ← Plan.need ((e.read src).blockedTurn ≠ some t.number) "attack prohibited"
  let _ ← Plan.need (dst = (cfg.roster p.other).leader ∨
    (e.read dst).orientation = .rested) "target active"
  let fresh := (e.read src).entered == t.number
  if fresh then
    let rush ← e.haste src
    let _ ← Plan.need (rush = true) "entered this turn"
    if t.personal == 1 then
      let allowed ← Plan.known cfg.rulings.firstHaste "first attack with haste"
      let _ ← Plan.need (allowed = true) "first turn"
  else
    let _ ← Plan.need (t.personal > 1) "first turn"
  return (e.rest src, ⟨e.ref src, e.ref dst, fresh, false⟩)

/-- Isolate the unresolved priority between haste and the first-turn ban.
    The other attack requirements are the same under both hypotheses. -/
theorem first_haste (e : Edit cfg b) (t : Turn) (src dst : CardId)
    (turn : t.personal = 1) (fresh : (e.read src).entered = t.number)
    (here : e.present t.actor src = true) (there : e.present t.actor.other dst = true)
    (ready : (e.read src).orientation = .active)
    (free : (e.read src).blockedTurn ≠ some t.number)
    (target : dst = (cfg.roster t.actor.other).leader ∨ (e.read dst).orientation = .rested)
    (rush : (e.haste src).eval = .ok true) :
    (e.declare t src dst).eval = (match cfg.rulings.firstHaste with
      | none => .unresolved "first attack with haste"
      | some false => .illegal "first turn"
      | some true => .ok (e.rest src, ⟨e.ref src, e.ref dst, true, false⟩)) := by
  simp [declare, turn, fresh, here, there, ready, free, target, Bind.bind, Plan.need,
    Plan.eval_bind, Plan.eval, rush, Plan.known]
  cases cfg.rulings.firstHaste with
  | none => rfl
  | some allowed => cases allowed <;> rfl

def knockOut (e : Edit cfg b) (c : CardId) :=
  (e.note (.ko [c])).move c.owner .field .trash c

theorem knockOut_effect {e f : Edit cfg b} {c : CardId}
    (ok : (e.knockOut c).eval = .ok f) :
    (f.board c.owner).zones = (e.board c.owner).zones.transfer .field .trash c ∧
    f.events = e.events ++ [.ko [c]] := by
  unfold knockOut at ok
  obtain ⟨board, events⟩ := move_effect ok
  rw [board, events, note_events]
  simp [Board.set, note]

def hit (e : Edit cfg b) (c : CardId) (d : Nat) : Plan (Edit cfg b) := do
  let hp ← Plan.printed ((cfg.card c).bind CardDef.hp) "target HP"
  let total := (e.read c).wounds + d
  let f := e.status c fun u => { u with wounds := total }
  if remaining hp total = 0 then f.knockOut c else return f

def applyDamage (e : Edit cfg b) (src dst : CardId) : Plan (Edit cfg b) := do
  if dst = (cfg.roster dst.owner).leader then
    let stats ← Plan.printed ((cfg.card src).bind CardDef.offense) "attacker DMG"
    return e.info dst.owner fun i => { i with life := i.life - damage stats .leader }
  e.hit dst (damage (← e.offense src) .character)

def resolve (e : Edit cfg b) (a : Attack) : Plan (Edit cfg b) := do
  if a.stopped then return e
  let src := a.source.id
  let dst := a.target.id
  if !(e.present src.owner src && e.present dst.owner dst &&
      e.ref src == a.source && e.ref dst == a.target) then
    return ← .question "combatant departed"
  if a.usedHaste then
    if !(← e.haste src) then return ← .question "haste lost"
  e.applyDamage src dst

theorem stopped (e : Edit cfg b) (a : Attack) :
    (e.resolve { a with stopped := true }).eval = .ok e := rfl

theorem hit_survives (e : Edit cfg b) (c : CardId) (d hp : Nat)
    (known : (cfg.card c).bind CardDef.hp = some hp) (live : (e.read c).wounds + d < hp) :
    ∃ f, (e.hit c d).eval = .ok f ∧ (f.read c).wounds = (e.read c).wounds + d ∧
      ∀ j, j ≠ c → f.read j = e.read j := by
  refine ⟨e.status c (fun u => { u with wounds := (e.read c).wounds + d }), ?_,
    by simp, fun j h => e.read_other h _⟩
  simp [hit, known, Plan.printed, Bind.bind, Pure.pure, Plan.bind, Plan.eval,
    remaining_zero, Nat.not_le.mpr live]

theorem hit_lethal (e : Edit cfg b) (c : CardId) (d hp : Nat)
    (known : (cfg.card c).bind CardDef.hp = some hp) (ko : hp ≤ (e.read c).wounds + d) :
    e.hit c d = (e.status c (fun u => { u with wounds := (e.read c).wounds + d })).knockOut c := by
  simp [hit, known, Plan.printed, Bind.bind, Plan.bind, remaining_zero, ko]

end NarutoCard.Edit
