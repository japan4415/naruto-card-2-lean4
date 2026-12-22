import NarutoCard.Game.OpOpponent
import NarutoCard.Game.Resume

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board} {e f : Edit cfg b} {t : Turn} {a : Activation}
    {q u : Queue}

theorem resolveOps_other (ok : (e.resolveOps t a q).eval = .ok (f, u)) :
    defeated .demo f.board a.reply.card.owner.other =
      defeated .demo e.board a.reply.card.owner.other := by
  unfold resolveOps at ok
  split at ok
  · obtain ⟨refund, _, result⟩ := Plan.eval_bind_ok.mp ok
    cases refund <;> cases result
    · rfl
    · have neq : a.reply.card.owner.other ≠ a.reply.card.owner := by
        cases a.reply.card.owner <;> decide
      simp [defeated, exhausted, Edit.refund, Board.set, neq]
  · exact Plan.fold_value
      (fun pair => defeated .demo pair.1.board a.reply.card.owner.other) ok
      (by rintro ⟨_, _⟩ _ ⟨_, _⟩ h; exact runOp_other h)

theorem resolveSupport_other (ok : (e.resolveSupport t a q).eval = .ok (f, u)) :
    defeated .demo f.board a.reply.card.owner.other =
      defeated .demo e.board a.reply.card.owner.other := by
  unfold resolveSupport at ok
  obtain ⟨⟨g, v⟩, ops, done⟩ := Plan.eval_bind_ok.mp ok
  have same := resolveOps_other ops
  dsimp only at done
  split at done
  · obtain ⟨_, _, destination⟩ := Plan.eval_bind_ok.mp done
    split at destination <;> try contradiction
    obtain ⟨_, moved, eq⟩ := Plan.eval_bind_ok.mp destination
    cases eq
    rw [defeated, exhausted, move_other moved]
    exact same
  · cases done
    exact same

theorem automatic_choice {c : Control} {p : Seat} {r : Request}
    (ok : (e.automatic t c).eval = .ok (f, .choose p r)) :
    c.adjudicated = true ∧ defeated .demo f.board p.other = defeated .demo e.board p.other ∧
      ∃ rest, r = .inspect rest := by
  cases c <;> simp only [automatic, Bind.bind, Plan.eval_bind_ok, Pure.pure, Plan.eval,
    Outcome.ok.injEq, Prod.mk.injEq, reduceCtorEq, and_false, exists_false,
    Plan.deny, ↓reduceDIte] at ok
  case phase phase =>
    cases phase <;> simp [Plan.eval_bind_ok, Plan.eval] at ok
  case declared attack =>
    obtain ⟨_, openOk, _, rfl⟩ := ok
    simp only [openWindow] at openOk
    split at openOk <;> simp [Plan.eval_bind_ok, Plan.eval, Bind.bind, Pure.pure] at openOk
  case resolving a q =>
    obtain ⟨⟨g, rest⟩, resolved, result⟩ := ok
    dsimp only at result
    split at result
    · split at result <;> try contradiction
      cases result
      exact ⟨rfl, resolveSupport_other resolved, rest, rfl⟩
    · have h := rest.next_checked
      simp only [Plan.eval, Outcome.ok.injEq, Prod.mk.injEq] at result
      rw [result.2] at h
      contradiction

end NarutoCard.Edit
