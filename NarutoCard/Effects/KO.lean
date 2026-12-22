module

public import NarutoCard.Game.Edit

@[expose] public section

namespace NarutoCard

/-- Resolve all KOs on this side at once. As with successive moves, each
    removed individual goes to the front of the existing trash pile. -/
def Zones.clearField (z : Zones) : Zones
  | .field => []
  | .trash => (z .field).reverse ++ z .trash
  | k => z k

theorem Zones.clearField_perm (z : Zones) : z.clearField.ids.Perm z.ids := by
  have swap : (z .support ++ (z .field).reverse).Perm (z .field ++ z .support) :=
    ((List.reverse_perm _).append_left _).trans List.perm_append_comm
  have all := ((swap.append_right (z .trash ++ z .exile)).append_left (z .hand)).append_left
    (z .deck)
  simpa [ids, order, clearField, List.append_assoc] using all

namespace Edit
variable {cfg : Config} {b : Board}

def koSide (e : Edit cfg b) (p : Seat) : Edit cfg b :=
  let s := e.board p
  ⟨e.board.set p { s with zones := s.zones.clearField }, fun h =>
    (e.keep h).set ((e.keep h p).zones (Zones.clearField_perm _) (e.keep h p).2.2.2.2), e.eventsRev⟩

def noteKOs (e : Edit cfg b) (victims : List CardId) :=
  if victims.isEmpty then e else e.note (.ko victims)

theorem noteKOs_events (e : Edit cfg b) (victims : List CardId) :
    (e.noteKOs victims).events =
      e.events ++ (if victims.isEmpty then [] else [.ko victims]) := by
  unfold noteKOs
  split <;> simp

def koAll (e : Edit cfg b) :=
  let victims := (e.board .first).zones .field ++ (e.board .second).zones .field
  ((e.koSide .first).koSide .second).noteKOs victims

theorem koAll_side (e : Edit cfg b) (p : Seat) :
    e.koAll.board p = { e.board p with zones := (e.board p).zones.clearField } := by
  simp only [koAll, noteKOs]
  split <;> cases p <;> rfl

theorem koAll_spec (e : Edit cfg b) (p : Seat) :
    (e.koAll.board p).zones .field = [] ∧
    (e.koAll.board p).zones .trash =
      ((e.board p).zones .field).reverse ++ (e.board p).zones .trash ∧
    ∀ k, k ≠ .field → k ≠ .trash → (e.koAll.board p).zones k = (e.board p).zones k := by
  rw [koAll_side]
  refine ⟨rfl, rfl, ?_⟩
  intro k nf nt
  cases k <;> first | rfl | contradiction

end Edit
end NarutoCard
