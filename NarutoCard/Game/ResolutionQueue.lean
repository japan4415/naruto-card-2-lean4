import NarutoCard.Game.ResolutionResources

namespace NarutoCard

theorem Plan.fold_preserves {α β : Type} {xs : List α} {op : β → α → Plan β}
    {x y : β} (inv : β → Prop) (ok : (xs.foldlM op x).eval = .ok y) (start : inv x)
    (keep : ∀ s a u, inv s → (op s a).eval = .ok u → inv u) : inv y := by
  induction xs generalizing x with
  | nil => cases ok; exact start
  | cons a xs ih =>
    simp only [List.foldlM_cons, Bind.bind, Plan.eval_bind_ok] at ok
    obtain ⟨s, first, tail⟩ := ok
    exact ih tail (keep x a s start first)

namespace Edit
variable {cfg : Config} {b : Board} {e f : Edit cfg b} {t : Turn} {a : Activation} {q u : Queue}

theorem runOp_intact {op : Op} (h : q.Intact cfg t e.board a)
    (ok : (runOp t a (e, q) op).eval = .ok (f, u)) :
    u.Intact cfg t f.board a := by
  cases op <;> simp only [runOp, Bind.bind, Plan.eval_bind_ok, Pure.pure, Plan.eval,
    Outcome.ok.injEq, Prod.mk.injEq] at ok
  case deploy =>
    split at ok <;> try contradiction
    obtain ⟨_, entered, eq⟩ := Plan.eval_bind_ok.mp ok
    cases eq
    exact h.deploy entered
  case heal | lose =>
    obtain ⟨rfl, rfl⟩ := ok
    exact h.info _ _
  case koAll =>
    obtain ⟨rfl, rfl⟩ := ok
    exact h.koAll
  case koRested =>
    obtain ⟨g, moved, rfl, rfl⟩ := ok
    have rest := Plan.fold_preserves (fun z => q.Intact cfg t z.board a) moved h
      (by
        intro s target v safe result
        split at result <;> try contradiction
        exact safe.move result (by decide) (by decide) (by simp))
    unfold noteKOs
    split <;> exact rest
  case koOne | bounce | doublePower =>
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    simp [Plan.eval_bind_ok, Plan.eval] at ok
    first
    | obtain ⟨_, moved, rfl, rfl⟩ := ok
      try simp only [note]
      exact h.move moved (by decide) (by decide) (by simp)
    | split at ok <;> try contradiction
      obtain ⟨rfl, rfl⟩ := ok
      exact h.info _ _
  case stop =>
    split at ok <;> try contradiction
    next attack active =>
      obtain ⟨rfl, rfl⟩ := ok
      split <;> exact h.stop active
  case negate =>
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    obtain ⟨rfl, rfl⟩ := ok
    exact h.negate _

theorem resolveOps_intact (h : q.Intact cfg t e.board a)
    (ok : (e.resolveOps t a q).eval = .ok (f, u)) :
    u.Intact cfg t f.board a := by
  unfold resolveOps at ok
  split at ok
  · obtain ⟨refund, _, result⟩ := Plan.eval_bind_ok.mp ok
    cases refund <;> cases result
    · exact h
    · exact h.refund
  · exact Plan.fold_preserves (fun z => z.2.Intact cfg t z.1.board a) ok h
      (by rintro ⟨_, _⟩ _ ⟨_, _⟩ prev used; exact runOp_intact prev used)

theorem resolveSupport_intact (h : q.Intact cfg t e.board a)
    (ok : (e.resolveSupport t a q).eval = .ok (f, u)) :
    u.Intact cfg t f.board a := by
  unfold resolveSupport at ok
  obtain ⟨⟨g, v⟩, ops, done⟩ := Plan.eval_bind_ok.mp ok
  have kept := resolveOps_intact h ops
  dsimp only at done
  split at done
  · obtain ⟨dst, _, destination⟩ := Plan.eval_bind_ok.mp done
    split at destination <;> try contradiction
    next allowed =>
      obtain ⟨_, moved, eq⟩ := Plan.eval_bind_ok.mp destination
      cases eq
      exact kept.move moved (by decide) (by intro h; subst dst; contradiction) (fun _ => rfl)
  · cases done
    exact kept

end Edit
end NarutoCard
