module

public import NarutoCard.Effects.Resolve

@[expose] public section

namespace NarutoCard

def exhausted (b : Board) (p : Seat) := ((b p).zones .deck).isEmpty

def defeated (edition : Edition) (b : Board) (p : Seat) : Bool :=
  (b p).info.life == 0 || (edition == .demo && exhausted b p)

def adjudicate (edition : Edition) (b : Board) (resume : Control) : Plan Control :=
  if edition == .retail && (exhausted b .first || exhausted b .second) then
    .question "retail deck exhaustion"
  else
    match defeated edition b .first, defeated edition b .second with
    | true, true => .question "simultaneous defeat"
    | true, false => .give (.won .second)
    | false, true => .give (.won .first)
    | false, false => .give resume

theorem demo_victory {b : Board} {p : Seat} (resume : Control)
    (loses : defeated .demo b p = true) (survives : defeated .demo b p.other = false) :
    (adjudicate .demo b resume).eval = .ok (.won p.other) := by
  cases p <;> simp_all [adjudicate, Seat.other, Plan.eval]

theorem demo_life_zero {b : Board} {p : Seat} (h : (b p).info.life = 0) :
    defeated .demo b p = true := by simp [defeated, h]

theorem demo_empty {b : Board} {p : Seat} (h : (b p).zones .deck = []) :
    defeated .demo b p = true := by simp [defeated, exhausted, h]

def Queue.next (q : Queue) : Control :=
  match q.pending with
  | a :: tail => .resolving a { q with pending := tail }
  | [] => match q.attack with
    | some a => .combat a
    | none => .phase .main

/-- The input owner follows the pending request, independently of whose turn it is. -/
def Control.player (t : Turn) : Control → Option Seat
  | .phase .main => some t.actor
  | .choose p _ => some p
  | .window w => some w.priority
  | _ => none

def Window.pass (w : Window) (r : Rulings) : Plan Control := do
  if !w.passed then return .window { w with priority := w.priority.other, passed := true }
  return (← w.close r).next

theorem first_pass (r : Rulings) (w : Window) (h : w.passed = false) :
    (w.pass r).eval = .ok (.window { w with priority := w.priority.other, passed := true }) := by
  simp [Window.pass, h, Pure.pure, Plan.eval]

end NarutoCard
