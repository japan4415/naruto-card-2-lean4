module

public import NarutoCard.Model.Catalog

@[expose] public section

namespace NarutoCard

/-- Zero-based elapsed turns. All public turn numbers start at one. -/
structure Turn where
  starter : Seat
  elapsed : Nat := 0
  deriving DecidableEq, Repr

namespace Turn

def number (t : Turn) := t.elapsed + 1
def actor (t : Turn) := if t.elapsed % 2 = 0 then t.starter else t.starter.other
def personal (t : Turn) := t.elapsed / 2 + 1
def next (t : Turn) : Turn := { t with elapsed := t.elapsed + 1 }

theorem alternate (t : Turn) : t.next.actor = t.actor.other := by
  unfold actor next
  dsimp only
  split <;> split <;> first | omega | simp

theorem personal_number (t : Turn) : t.personal = (t.number + 1) / 2 := by
  unfold personal number
  omega

theorem next_personal (t : Turn) : t.next.next.personal = t.personal + 1 := by
  simp only [personal, next]
  omega

end Turn

/-- Research §2. The demo supplies one optional full redraw per player. -/
structure Schedule where
  hand : Nat
  bonus : Nat
  redraw : Bool
  openingDraw : Nat
  regularDraw : Nat
  deriving DecidableEq, Repr

def Schedule.drawCount (r : Schedule) (t : Turn) :=
  if t.number = 1 then r.openingDraw else r.regularDraw

def Edition.schedule : Edition → Option Schedule
  | .demo => some ⟨5, 2, true, 1, 2⟩
  | .retail => none

theorem Schedule.later (r : Schedule) (t : Turn) :
    r.drawCount t.next = r.regularDraw := by
  simp [drawCount, Turn.number, Turn.next]

inductive Phase where
  | refresh | draw | main | endTurn
  deriving DecidableEq, Repr

def Phase.advance (t : Turn) : Phase → Turn × Phase
  | .refresh => (t, .draw)
  | .draw => (t, .main)
  | .main => (t, .endTurn)
  | .endTurn => (t.next, .refresh)

theorem Phase.changes_turn (t : Turn) (p : Phase) :
    (p.advance t).1.actor ≠ t.actor ↔ p = .endTurn := by
  have ne : t.actor.other ≠ t.actor := by cases t.actor <;> decide
  cases p <;> simp [advance, Turn.alternate, ne]

end NarutoCard
