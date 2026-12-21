import NarutoCard.Effects.Leader

namespace NarutoCard

inductive Answer where
  | card (id : CardId)
  | skip
  | search (src : Zone) (id : CardId) (shuffle : Option (List CardId))
  deriving DecidableEq, Repr

namespace Edit
variable {cfg : Config} {b : Board}

def sacrifice (e : Edit cfg b) (p : Seat) (a b' : CardId) (n : Nat) :
    Plan (Edit cfg b) := do
  let _ ← Plan.need (a ≠ b') "two distinct characters"
  let field := (e.board p).zones .field
  let _ ← Plan.need (a ∈ field ∧ b' ∈ field) "own field"
  if n > 0 then
    let x ← e.offense a
    let y ← e.offense b'
    let _ ← Plan.need (n ≤ x.power ∧ n ≤ y.power) "insufficient power"
  let f ← e.move p .field .trash a
  f.move p .field .trash b'

theorem no_double_sacrifice (e : Edit cfg b) (p : Seat) (c : CardId) (n : Nat) :
    (e.sacrifice p c c n).eval = .illegal "two distinct characters" := by
  simp [sacrifice, Plan.need, Bind.bind, Plan.bind, Plan.eval]

def playEX (e : Edit cfg b) (t : Turn) (c a b' : CardId) :
    Plan (Edit cfg b × Control) := do
  let p := t.actor
  let _ ← Plan.need (cfg.isKind c .ex = true ∧ c ∈ (e.board p).zones .hand) "EX in hand"
  let req ← Plan.printed ((cfg.card c).bind CardDef.ex) "EX condition"
  let f ← e.sacrifice p a b' req.minimumPower
  let g ← f.enter t p .hand c
  let request := match req.onEntry with
    | .twin => Request.twin c
    | .block => Request.block t.next.number
  return (g, .choose p request)

def matchesCard (cfg : Config) (src dst : CardId) : Plan Bool := do
  match ← Plan.known cfg.rulings.sameCard "definition of same card" with
  | .number => return (cfg.key src).number == (cfg.key dst).number
  | .name =>
    let a ← Plan.printed ((cfg.card src).bind CardDef.printedName) "name"
    let b' ← Plan.printed ((cfg.card dst).bind CardDef.printedName) "name"
    return a == b'

def onEntry (_e : Edit cfg b) (p : Seat) (c : CardId) : Control :=
  match (cfg.card c).bind CardDef.lockIfRevealed with
  | some trait => .choose p (.conditionalBlock trait)
  | none => .phase .main

def revealTop (e : Edit cfg b) (p : Seat) : Plan (Edit cfg b × CardId) := do
  let c :: _ := (e.board p).zones .deck | .question "empty deck on reveal"
  return (e.info p (fun i => { i with reveals := c :: i.reveals }), c)

theorem reveal_keeps_deck {e f : Edit cfg b} {c : CardId} {p : Seat}
    (h : (e.revealTop p).eval = .ok (f, c)) :
    (f.board p).zones = (e.board p).zones ∧ ((e.board p).zones .deck).head? = some c := by
  unfold revealTop at h
  split at h
  · next x xs hx =>
    cases h
    simp [info, Board.set, hx]
  · contradiction

def answer (e : Edit cfg b) (t : Turn) (p : Seat) (r : Request) (a : Answer) :
    Plan (Edit cfg b) := do
  match r, a with
  | .hand dst, .card c => e.selectHand p dst c
  | .block n, .card c =>
    let _ ← Plan.need (e.present c.owner c = true) "leader or character"
    return e.status c fun u => { u with blockedTurn := some n }
  | .conditionalBlock trait, .card c =>
    let _ ← Plan.need (e.present c.owner c = true) "leader or character"
    let (f, top) ← e.revealTop p
    let d ← Plan.printed (cfg.card top) "revealed card"
    if trait ∈ d.traits then
      return f.status c fun u => { u with blockedTurn := some t.next.number }
    return f
  | .twin _, .skip => return e
  | .twin src, .search z c order =>
    let _ ← Plan.need ((z = .deck ∨ z = .trash) ∧ c ∈ (e.board p).zones z) "search zone"
    let same ← matchesCard cfg src c
    let _ ← Plan.need (same = true) "not the same card"
    let f ← e.enter t p z c true
    let shuffle ← if z = .deck then Plan.known cfg.rulings.shuffleSearch "shuffle after search"
                  else pure false
    match shuffle, order with
    | true, some xs => f.shuffle p xs
    | false, none => return f
    | _, _ => Plan.deny "wrong shuffle input"
  | _, _ => Plan.deny "wrong answer"

end Edit
end NarutoCard
