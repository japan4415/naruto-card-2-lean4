module

public import NarutoCard.Game.Plan
public import NarutoCard.Core.Draws

@[expose] public section

namespace NarutoCard

/-- Events belong to one successful input. A list of victims records one
    group, without choosing an order in which triggers should fire. -/
inductive Event where
  | ko (victims : List CardId)
  | exCost (materials : List CardId)
  | stopped (attack : Attack)
  | negated (source target : Nat)
  deriving DecidableEq, Repr

/-- A finite sequence of edits carries its preservation proof. Failure
    yields no edit, including when a later premise of the same step fails. -/
structure Edit (cfg : Config) (start : Board) where
  board : Board
  keep : Board.OK cfg start → Board.OK cfg board
  eventsRev : List Event

namespace Edit
variable {cfg : Config} {b : Board}

def begin (cfg : Config) (b : Board) : Edit cfg b := ⟨b, id, []⟩

def note (e : Edit cfg b) (ev : Event) : Edit cfg b :=
  { e with eventsRev := ev :: e.eventsRev }

def events (e : Edit cfg b) := e.eventsRev.reverse

@[simp] theorem note_events (e : Edit cfg b) (ev : Event) :
    (e.note ev).events = e.events ++ [ev] := by simp [events, note]

def info (e : Edit cfg b) (p : Seat) (f : Info → Info) : Edit cfg b :=
  ⟨e.board.set p { e.board p with info := f (e.board p).info },
   fun h => (e.keep h).set ((e.keep h p).info _), e.eventsRev⟩

def status (e : Edit cfg b) (c : CardId) (f : Status → Status) : Edit cfg b :=
  e.info c.owner (fun i => i.modify c f)

def read (e : Edit cfg b) (c : CardId) := (e.board c.owner).info.status c

@[simp] theorem read_status (e : Edit cfg b) (c : CardId) (f : Status → Status) :
    (e.status c f).read c = f (e.read c) := by
  simp [read, status, info, Board.set]

theorem read_other (e : Edit cfg b) {c j : CardId} (ne : j ≠ c) (f : Status → Status) :
    (e.status c f).read j = e.read j := by
  simp only [read, status, info, Board.set]
  split
  · next h => rw [Info.unchanged _ ne, h]
  · rfl

def pay (e : Edit cfg b) (p : Seat) (n : Nat) (picks : List CardId) :
    Plan (Edit cfg b) := do
  let s := e.board p
  let hp ← Plan.need (s.chakra.CanPay n picks) "chakra"
  let t := { s.chakra with spent := picks ++ s.chakra.spent }
  have hpay : s.chakra.payChakra n picks = some t :=
    Chakra.pay_spec.mpr ⟨hp.down, rfl, rfl⟩
  return ⟨e.board.set p { s with chakra := t }, fun h =>
    (e.keep h).set ((e.keep h p).chakra rfl (Chakra.pay_valid (e.keep h p).2.2.2.1 hpay)), e.eventsRev⟩

def recover (e : Edit cfg b) (p : Seat) : Edit cfg b :=
  let s := e.board p
  ⟨e.board.set p { s with chakra := s.chakra.recover }, fun h =>
    (e.keep h).set ((e.keep h p).chakra rfl
      ⟨(e.keep h p).2.2.2.1.1, .nil, List.nil_subset _⟩), e.eventsRev⟩

def move (e : Edit cfg b) (p : Seat) (src dst : Zone) (c : CardId) :
    Plan (Edit cfg b) := do
  let s := e.board p
  let valid ← Plan.need (src ≠ dst ∧ c ∈ s.zones src) "zone or individual"
  let z := s.zones.transfer src dst c
  have moved : s.zones.move src dst c = some z := by
    rw [Zones.move, ite_eq_left valid.down]
  let bounded ← Plan.need (cfg.SupportRow (z .support)) "support capacity or type"
  return ⟨e.board.set p { s with zones := z }, fun h =>
    (e.keep h).set ((e.keep h p).zones (Zones.move_perm moved) bounded.down), e.eventsRev⟩

theorem move_effect {e f : Edit cfg b} {p : Seat} {src dst : Zone} {c : CardId}
    (ok : (e.move p src dst c).eval = .ok f) :
    f.board = e.board.set p { e.board p with zones := (e.board p).zones.transfer src dst c } ∧
    f.events = e.events := by
  simp only [move, Plan.need, Bind.bind, Plan.bind, Pure.pure, Plan.eval] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact ⟨rfl, rfl⟩

def shuffle (e : Edit cfg b) (p : Seat) (xs : List CardId) : Plan (Edit cfg b) := do
  let s := e.board p
  let valid ← Plan.need (xs.Perm (s.zones .deck)) "not a permutation"
  let z := s.zones.put .deck xs
  have perm : s.zones.shuffle xs = some z := by
    rw [Zones.shuffle, ite_eq_left valid.down]
  return ⟨e.board.set p { s with zones := z }, fun h =>
    (e.keep h).set ((e.keep h p).zones (Zones.shuffle_perm perm) (e.keep h p).2.2.2.2), e.eventsRev⟩

theorem draw_top {z w : Zones} {x : CardId} {xs : List CardId}
    (top : z .deck = x :: xs) (move : z.move .deck .hand x = some w) :
    Draw ⟨z .deck, z .hand⟩ () ⟨w .deck, w .hand⟩ := by
  obtain ⟨_, _, deck, hand, _⟩ := Zones.move_spec.mp move
  rw [deck, hand, top, List.erase_cons_head]
  constructor

def dealMore (z : Zones) (n : Nat) : Zones
  | .deck => (z .deck).drop n
  | .hand => ((z .deck).take n).reverse ++ z .hand
  | k => z k

theorem dealMore_run (z : Zones) (n : Nat) (h : n ≤ (z .deck).length) :
    Run Draw ⟨z .deck, z .hand⟩ (List.replicate n ())
      ⟨dealMore z n .deck, dealMore z n .hand⟩ := by
  obtain ⟨⟨xs, ys⟩, run⟩ := (draws_possible_iff ⟨z .deck, z .hand⟩
    (List.replicate n ())).mpr (by simpa using h)
  obtain ⟨d, a⟩ := draws_state run
  simp only [List.length_replicate] at d a
  subst xs; subst ys
  exact run

theorem dealMore_perm (z : Zones) (n : Nat) (h : n ≤ (z .deck).length) :
    (dealMore z n).ids.Perm z.ids := by
  have perm := draws_perm (dealMore_run z n h)
  simpa only [Zones.ids, Zones.order, List.flatMap_cons, List.flatMap_nil,
    List.append_assoc, List.append_nil, dealMore] using
    perm.append_right (z .field ++ z .support ++ z .trash ++ z .exile)

def draw (e : Edit cfg b) (p : Seat) (n : Nat) : Plan (Edit cfg b) :=
  let s := e.board p
  if h : n ≤ (s.zones .deck).length then
    .give ⟨e.board.set p { s with zones := dealMore s.zones n }, fun hs =>
      (e.keep hs).set ((e.keep hs p).zones (dealMore_perm _ _ h) (e.keep hs p).2.2.2.2), e.eventsRev⟩
  else .question "deck exhaustion during draw"

end Edit
end NarutoCard
