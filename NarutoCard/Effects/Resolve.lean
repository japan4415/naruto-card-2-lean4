module

public import NarutoCard.Effects.Support
public import NarutoCard.Effects.KO

@[expose] public section

namespace NarutoCard

def Window.close (w : Window) (r : Rulings) : Plan Queue := do
  if w.pending.length ≤ 1 then return ⟨w.attack, w.pending⟩
  let newest ← Plan.known r.newestFirst "multiple support resolution order"
  return ⟨w.attack, if newest then w.pending else w.pending.reverse⟩

namespace Edit
variable {cfg : Config} {b : Board}

def refund (e : Edit cfg b) (p : Seat) (cost : List CardId) : Edit cfg b :=
  let s := e.board p
  let t : Chakra := { s.chakra with spent := s.chakra.spent.filter (fun c => !cost.contains c) }
  have sub : t.spent.Sublist s.chakra.spent := List.filter_sublist
  ⟨e.board.set p { s with chakra := t }, fun h =>
    let valid := (e.keep h p).2.2.2.1
    (e.keep h).set ((e.keep h p).chakra rfl
      ⟨valid.1, valid.2.1.sublist sub, sub.subset.trans valid.2.2⟩), e.eventsRev⟩

def runOp (t : Turn) (a : Activation) (state : Edit cfg b × Queue) (op : Op) :
    Plan (Edit cfg b × Queue) := do
  let (e, q) := state
  let c := a.reply.card
  let p := c.owner
  match op with
  | .deploy =>
    if c ∉ (e.board p).zones .support then return ← .question "support departed"
    return (← e.enter t p .support c, q)
  | .stop =>
    let some attack := q.attack | .missing "stop outside attack"
    let f := if attack.stopped then e else e.note (.stopped attack)
    return (f, { q with attack := some { attack with stopped := true } })
  | .heal n => return (e.info p (fun i => { i with life := i.life + n }), q)
  | .lose n => return (e.info p (fun i => { i with life := i.life - n }), q)
  | .koAll => return (e.koAll, q)
  | .koOne | .bounce | .doublePower =>
    let [target] := a.refs | .missing "character reference"
    let id := target.id
    if e.ref id != target || !((e.board id.owner).zones .field).contains id then
      return ← .question "selected character departed"
    if op == .doublePower then
      if (e.read id).doubled then return ← .question "repeated doubling"
      return (e.status id fun u => { u with doubled := true }, q)
    let dst := if op == .bounce then Zone.hand else .trash
    let f ← e.move id.owner .field dst id
    return (if op == .bounce then f else f.note (.ko [id]), q)
  | .koRested =>
    let f ← a.refs.foldlM (fun f target => do
      if f.ref target.id != target || !f.rested target.id then
        return ← .question "target changed before KO"
      f.move target.id.owner .field .trash target.id) e
    return (f.noteKOs (a.refs.map Reference.id), q)
  | .negate =>
    let some id := a.reply.against | .missing "negation target"
    if !q.pending.any (fun x => x.serial == id) then
      return ← .question "target already resolved"
    let rest := q.pending.map (fun x => if x.serial = id then { x with negated := true } else x)
    return (e.note (.negated a.serial id), { q with pending := rest })

theorem stop_event (t : Turn) (e : Edit cfg b) (a : Activation) (x : Attack)
    (pending : List Activation) (live : x.stopped = false) :
    (runOp t a (e, ⟨some x, pending⟩) .stop).eval =
      .ok (e.note (.stopped x), ⟨some { x with stopped := true }, pending⟩) := by
  simp [runOp, live, Pure.pure, Plan.eval]

theorem negate_event (t : Turn) (e : Edit cfg b) (a : Activation) (q : Queue) (id : Nat)
    (target : a.reply.against = some id)
    (pending : q.pending.any (fun x => x.serial == id) = true) :
    (runOp t a (e, q) .negate).eval =
      .ok (e.note (.negated a.serial id), { q with
        pending := q.pending.map (fun x => if x.serial = id then { x with negated := true } else x) }) := by
  simp [runOp, target, pending, Pure.pure, Plan.eval]

def resolveOps (e : Edit cfg b) (t : Turn) (a : Activation) (tail : Queue) :
    Plan (Edit cfg b × Queue) := do
  if a.negated then
    let refund ← Plan.known cfg.rulings.refundNegated "refund negated payment"
    return (if refund then e.refund a.reply.card.owner a.reply.cost else e, tail)
  a.ops.foldlM (runOp t a) (e, tail)

theorem negated_skips_ops (t : Turn) (e : Edit cfg b) (a : Activation) (q : Queue)
    (off : a.negated = true) (refund : Bool) (known : cfg.rulings.refundNegated = some refund) :
    (e.resolveOps t a q).eval =
      .ok (if refund then e.refund a.reply.card.owner a.reply.cost else e, q) := by
  simp [resolveOps, off, Plan.known, known, Bind.bind, Plan.bind, Pure.pure, Plan.eval]

def resolveSupport (e : Edit cfg b) (t : Turn) (a : Activation) (tail : Queue) :
    Plan (Edit cfg b × Queue) := do
  let c := a.reply.card
  let p := c.owner
  let (f, q) ← e.resolveOps t a tail
  if c ∈ (f.board p).zones .support then
    let dst ← Plan.known cfg.rulings.spentDestination "spent support destination"
    if dst != .trash && dst != .exile then return ← .missing "support destination"
    return (← f.move p .support dst c, q)
  return (f, q)

theorem runOps_preserve (t : Turn) (a : Activation) (ops : List Op)
    (s u : Edit cfg b × Queue) (_ : (ops.foldlM (runOp t a) s).Allows u) :
    Board.OK cfg b → Board.OK cfg u.1.board := u.1.keep

theorem one_support (r : Rulings) (w : Window) (a : Activation) (h : w.pending = [a]) :
    (w.close r).eval = .ok ⟨w.attack, [a]⟩ := by
  simp [Window.close, h, Pure.pure, Plan.eval]

end Edit
end NarutoCard
