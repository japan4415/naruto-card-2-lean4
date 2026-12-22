import NarutoCard.Game.AnswerOpponent

namespace NarutoCard

theorem Plan.fold_value {α β γ : Type} {xs : List α} {op : β → α → Plan β}
    {x y : β} (value : β → γ) (ok : (xs.foldlM op x).eval = .ok y)
    (keep : ∀ s a u, (op s a).eval = .ok u → value u = value s) :
    value y = value x := by
  induction xs generalizing x with
  | nil => cases ok; rfl
  | cons a xs ih =>
    simp only [List.foldlM_cons, Bind.bind, Plan.eval_bind_ok] at ok
    obtain ⟨s, first, tail⟩ := ok
    exact (ih tail).trans (keep x a s first)

namespace Edit
variable {cfg : Config} {b : Board} {e f : Edit cfg b}

theorem move_defeat {p : Seat} {c : CardId} {src dst : Zone} (who : Seat)
    (ok : (e.move p src dst c).eval = .ok f) (out : src ≠ .deck) (into : dst ≠ .deck) :
    defeated .demo f.board who = defeated .demo e.board who := by
  by_cases h : who = p <;> simp [defeated, exhausted, (move_effect ok).1, Board.set,
    Zones.transfer, h, out.symm, into.symm]

/-- Even effects that KO the opposing field do not change the opposing
    player's deck or life. Loss and healing apply to the source owner. -/
theorem runOp_other {t : Turn} {a : Activation} {q u : Queue} {op : Op}
    (ok : (runOp t a (e, q) op).eval = .ok (f, u)) :
    defeated .demo f.board a.reply.card.owner.other =
      defeated .demo e.board a.reply.card.owner.other := by
  have neq : a.reply.card.owner.other ≠ a.reply.card.owner := by
    cases a.reply.card.owner <;> decide
  cases op <;> simp only [runOp, Bind.bind, Plan.eval_bind_ok, Pure.pure, Plan.eval,
    Outcome.ok.injEq, Prod.mk.injEq] at ok
  case deploy =>
    split at ok <;> try contradiction
    simp only [Plan.eval_bind_ok, Plan.eval, Outcome.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨_, entered, rfl, _⟩ := ok
    rw [defeated, exhausted, (enter_effect entered).2.1]; rfl
  case heal | lose =>
    obtain ⟨rfl, _⟩ := ok
    simp [defeated, exhausted, info, Board.set, neq]
  case koAll =>
    obtain ⟨rfl, _⟩ := ok
    rw [defeated, exhausted, koAll_side]; rfl
  case koRested =>
    obtain ⟨g, moved, rfl, _⟩ := ok
    have same := Plan.fold_value (fun h => defeated .demo h.board a.reply.card.owner.other) moved
      (by
        intro s target v result
        split at result <;> try contradiction
        exact move_defeat _ result (by decide) (by decide))
    unfold noteKOs
    split <;> exact same
  case koOne | bounce | doublePower =>
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    simp [Plan.eval_bind_ok, Plan.eval] at ok
    first
    | obtain ⟨_, moved, rfl, _⟩ := ok
      try simp only [note]
      exact move_defeat _ moved (by decide) (by decide)
    | split at ok <;> try contradiction
      obtain ⟨rfl, _⟩ := ok
      exact status_defeat ..
  case stop =>
    split at ok <;> try contradiction
    obtain ⟨rfl, _⟩ := ok
    split <;> rfl
  case negate =>
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    obtain ⟨rfl, _⟩ := ok
    rfl

end Edit
end NarutoCard
