import NarutoCard.Effects.Power

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board}

def cycle (e : Edit cfg b) (t : Turn) (whereTo : Destination) :
    Plan (Edit cfg b × Control) := do
  let f ← e.draw t.actor 1
  if ((f.board t.actor).zones .deck).isEmpty then
    let loses ← Plan.known cfg.rulings.loseDuringEffect "empty before choice"
    if loses then return (f, .won t.actor.other)
  return (f, .choose t.actor (.hand whereTo))

def selectHand (e : Edit cfg b) (p : Seat) (whereTo : Destination) (c : CardId) :=
  e.move p .hand (match whereTo with | .top => .deck | .exile => .exile) c

def useMain (e : Edit cfg b) (t : Turn) (id : EffectId) (pay : List CardId)
    (target : Option CardId) : Plan (Edit cfg b × Control) := do
  let (f, effect) ← e.activate t id pay
  match effect, target with
  | .boost n, some c => return (← f.strengthen t c n, .phase .main)
  | .cycle dst, none => f.cycle t dst
  | .readySummon n, none =>
    let _ ← Plan.need (((e.board t.actor).zones .field).length ≤ n) "too many characters"
    return (f.status (cfg.roster t.actor).summon (fun u => { u with orientation := .active }),
      .phase .main)
  | _, _ => Plan.deny "incorrect number of targets"

theorem cycle_pending (e f : Edit cfg b) (t : Turn) (dst : Destination)
    (h : (e.draw t.actor 1).eval = .ok f)
    (nonempty : (f.board t.actor).zones .deck ≠ []) :
    (e.cycle t dst).eval = .ok (f, .choose t.actor (.hand dst)) := by
  simp [cycle, Bind.bind, Plan.eval_bind, h, nonempty, Pure.pure, Plan.eval]

end NarutoCard.Edit
