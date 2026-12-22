module

public import NarutoCard.Effects.Power

@[expose] public section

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

theorem draw_one_hand {e f : Edit cfg b} {p : Seat}
    (h : (e.draw p 1).eval = .ok f) : (f.board p).zones .hand ≠ [] := by
  simp only [draw] at h
  split at h
  · next enough =>
    cases h
    have pos : 1 ≤ ((e.board p).zones .deck).length := enough
    cases hd : (e.board p).zones .deck with
    | nil => simp [hd] at pos
    | cons x xs => simp [Board.set, dealMore, hd]
  · contradiction

theorem cycle_pending (e f : Edit cfg b) (t : Turn) (dst : Destination)
    (h : (e.draw t.actor 1).eval = .ok f)
    (nonempty : (f.board t.actor).zones .deck ≠ []) :
    (e.cycle t dst).eval = .ok (f, .choose t.actor (.hand dst)) := by
  simp [cycle, Bind.bind, Plan.eval_bind, h, nonempty, Pure.pure, Plan.eval]

/-- With exactly one card, the draw succeeds and empties the deck.
    Whether the player can still choose a card depends on the ruling. -/
theorem cycle_last (e : Edit cfg b) (t : Turn) (dst : Destination) (c : CardId)
    (last : (e.board t.actor).zones .deck = [c]) :
    ∃ f, (e.draw t.actor 1).eval = .ok f ∧
      (f.board t.actor).zones .deck = [] ∧
      (f.board t.actor).zones .hand = c :: (e.board t.actor).zones .hand ∧
      (e.cycle t dst).eval = (match cfg.rulings.loseDuringEffect with
        | none => .unresolved "empty before choice"
        | some true => .ok (f, .won t.actor.other)
        | some false => .ok (f, .choose t.actor (.hand dst))) := by
  have draw : ∃ f, (e.draw t.actor 1).eval = .ok f := by
    simp [Edit.draw, last, Plan.eval]
  obtain ⟨f, h⟩ := draw
  have piles : (f.board t.actor).zones .deck = [] ∧
      (f.board t.actor).zones .hand = c :: (e.board t.actor).zones .hand := by
    simp only [Edit.draw] at h
    split at h
    · cases h
      simp [Board.set, dealMore, last]
    · contradiction
  refine ⟨f, h, piles.1, piles.2, ?_⟩
  simp [cycle, Bind.bind, Plan.eval_bind, h, piles.1, Plan.known]
  cases cfg.rulings.loseDuringEffect with
  | none => rfl
  | some now => cases now <;> rfl

/-- Returning a chosen card replenishes an empty deck. Exiling it cannot.
    The choice may be any hand card, including the one just drawn. -/
theorem select_empty (e : Edit cfg b) (p : Seat) (dst : Destination) (c : CardId)
    (hb : Board.OK cfg b) (empty : (e.board p).zones .deck = [])
    (mem : c ∈ (e.board p).zones .hand) :
    ∃ f, (e.selectHand p dst c).eval = .ok f ∧
      (f.board p).zones .hand = ((e.board p).zones .hand).erase c ∧
      (f.board p).zones .deck = (if dst = .top then [c] else []) ∧
      (f.board p).zones .exile =
        (if dst = .exile then c :: (e.board p).zones .exile else (e.board p).zones .exile) := by
  have row := (e.keep hb p).2.2.2.2
  cases dst <;> simp [selectHand, move, Plan.need, Plan.eval, Bind.bind, Plan.bind,
    Pure.pure, mem, Board.set, Zones.transfer, empty, row]

end NarutoCard.Edit
