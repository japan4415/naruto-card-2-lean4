import NarutoCard.Game.PairCoverage

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board}

def RestedKnown (e : Edit cfg b) : List Reference → Prop
  | [] => True
  | x :: xs => e.ref x.id = x ∧ e.rested x.id = true ∧
      ∀ g, (e.move x.id.owner .field .trash x.id).Allows g → g.RestedKnown xs

private theorem rested_covered_iff (e : Edit cfg b) (xs : List Reference) :
    (xs.foldlM (m := Plan) (fun (f : Edit cfg b) target => do
      if f.ref target.id != target || !f.rested target.id then
        return ← .question "target changed before KO"
      f.move target.id.owner .field .trash target.id) e).Covered ↔ e.RestedKnown xs := by
  induction xs generalizing e with
  | nil => exact iff_of_true trivial trivial
  | cons x xs ih =>
    simp only [List.foldlM_cons, RestedKnown, Bind.bind]
    split
    · next bad =>
      simp [Plan.bind, Plan.Covered]
      intro ref rested
      simp [ref, rested] at bad
    · next good =>
      simp at good
      simp only [Plan.covered_bind_iff, move_covered, Plan.eval_ok, ih, good.1, good.2, true_and]

def OpKnown (e : Edit cfg b) (a : Activation) (q : Queue) (op : Op) : Prop :=
  match op with
  | .deploy => a.reply.card ∈ (e.board a.reply.card.owner).zones .support
  | .stop => q.attack.isSome = true
  | .heal _ | .lose _ | .koAll => True
  | .koOne | .bounce | .doublePower =>
    match a.refs with
    | [x] => e.ref x.id = x ∧ x.id ∈ (e.board x.id.owner).zones .field ∧
      (op = .doublePower → (e.read x.id).doubled = false)
    | _ => False
  | .koRested => e.RestedKnown a.refs
  | .negate => ∃ id, a.reply.against = some id ∧ ∃ x ∈ q.pending, x.serial = id

theorem op_covered_iff (e : Edit cfg b) (t : Turn) (a : Activation) (q : Queue) (op : Op) :
    (runOp t a (e, q) op).Covered ↔ e.OpKnown a q op := by
  cases op <;> simp only [runOp, OpKnown, Bind.bind, Pure.pure]
  case deploy =>
    split
    · simp_all [Plan.Covered]
    · simp_all [Plan.covered_bind_iff, enter_covered, Plan.Covered]
  case stop => cases q.attack <;> simp [Plan.Covered]
  case koRested =>
    rw [Plan.covered_bind_iff, rested_covered_iff]
    simp [Plan.Covered]
  case negate =>
    cases a.reply.against
    · simp [Plan.Covered]
    · simp
      split <;> simp_all [Plan.Covered]
  case koOne | bounce | doublePower =>
    split
    · split
      · next bad =>
        simp at bad
        simp [Plan.Covered]
        grind
      · next good =>
        simp at good
        simp [Plan.covered_bind_iff, move_covered, Plan.Covered]
        split <;> simp_all [Plan.Covered]
    · simp_all [Plan.Covered]
  all_goals exact iff_of_true trivial trivial

end NarutoCard.Edit
