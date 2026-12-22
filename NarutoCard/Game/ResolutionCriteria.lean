import NarutoCard.Game.OperationCriteria
import NarutoCard.Game.SupportResume

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board}

def OperationsKnown (t : Turn) (a : Activation) (state : Edit cfg b × Queue) : List Op → Prop
  | [] => True
  | op :: ops => state.1.OpKnown a state.2 op ∧
      ∀ next, (runOp t a state op).Allows next → OperationsKnown t a next ops

theorem operations_covered_iff (t : Turn) (a : Activation) (state : Edit cfg b × Queue)
    (ops : List Op) :
    (ops.foldlM (runOp t a) state).Covered ↔ OperationsKnown t a state ops := by
  induction ops generalizing state with
  | nil => exact iff_of_true trivial trivial
  | cons op ops ih =>
    obtain ⟨e, q⟩ := state
    simp only [List.foldlM_cons, Bind.bind, Plan.covered_bind_iff, Plan.eval_ok, op_covered_iff,
      OperationsKnown, ih]

/-- Negation bypasses the entire text. Only a support still occupying
    its slot after this stage needs a destination. -/
def SupportKnown (e : Edit cfg b) (t : Turn) (a : Activation) (q : Queue) : Prop :=
  (if a.negated then cfg.rulings.refundNegated.isSome = true
   else OperationsKnown t a (e, q) a.ops) ∧
  ∀ f rest, (e.resolveOps t a q).Allows (f, rest) →
    a.reply.card ∈ (f.board a.reply.card.owner).zones .support →
      cfg.rulings.spentDestination = some .trash ∨ cfg.rulings.spentDestination = some .exile

theorem support_covered_iff (e : Edit cfg b) (t : Turn) (a : Activation) (q : Queue) :
    (e.resolveSupport t a q).Covered ↔ e.SupportKnown t a q := by
  simp only [resolveSupport, Bind.bind, Plan.covered_bind_iff, Plan.eval_ok, SupportKnown]
  apply and_congr
  · unfold resolveOps
    split
    · cases cfg.rulings.refundNegated <;>
        simp [Plan.known, Pure.pure, Bind.bind, Plan.bind, Plan.Covered]
    · exact operations_covered_iff ..
  · rw [Prod.forall]
    apply forall_congr'
    intro f
    apply forall_congr'
    intro rest
    apply forall_congr'
    intro _
    split
    · next slot =>
      cases cfg.rulings.spentDestination with
      | none => simp [slot, Plan.known, Plan.bind, Plan.Covered]
      | some dst =>
        cases dst <;> simp [slot, Plan.known, Plan.bind, Plan.Covered,
          Plan.covered_bind_iff, move_covered, Pure.pure]
    · next gone => simp [gone, Plan.Covered, Pure.pure]

end NarutoCard.Edit
