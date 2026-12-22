import NarutoCard.Game.ResponseCriteria

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board} {e f : Edit cfg b} {t : Turn}
    {w v : Window} {r : Reply}

def activation (e : Edit cfg b) (w : Window) (r : Reply) (s : Support) : Activation :=
  ⟨w.pending.length, r, r.targets.map e.ref, s.ops, false⟩

def Response (e : Edit cfg b) (t : Turn) (w : Window) (r : Reply)
    (f : Edit cfg b) (v : Window) : Prop :=
    ∃ s g, (cfg.card r.card).bind CardDef.support = some s ∧
      r.card.owner = w.priority ∧
      w.pending.all (fun a => a.reply.card != r.card) = true ∧
      e.offer t w s = true ∧ e.TargetsLegal w r s.targets ∧
      ((r.card ∈ (e.board w.priority).zones .support ∧ g = e) ∨
        (r.card ∉ (e.board w.priority).zones .support ∧ w.priority = t.actor ∧
          r.card ∈ (e.board w.priority).zones .hand ∧
          ((e.board w.priority).zones .support).length < 5 ∧
          (e.setSupport w.priority r.card).eval = .ok g)) ∧
      (g.pay w.priority s.cost r.cost).eval = .ok f ∧ v = w.after (e.activation w r s)

theorem responded (ok : (e.respond t w r).eval = .ok (f, v)) : e.Response t w r f v := by
  simp only [respond, Bind.bind, Plan.eval_bind_ok, Pure.pure] at ok
  obtain ⟨available, _, _, _, s, support, offer, _, ⟨⟩, targets, rest⟩ := ok
  have text : (cfg.card r.card).bind CardDef.support = some s := by
    unfold requireSupport at support
    split at support
    · cases support; assumption
    · split at support <;> contradiction
  have legal := (targets_iff ..).mp targets
  split at rest
  · next slot =>
    obtain ⟨g, given, after⟩ := Plan.eval_bind_ok.mp rest
    cases given
    obtain ⟨_, pay, eq⟩ := Plan.eval_bind_ok.mp after
    cases eq
    exact ⟨s, _, text, available.down.1, available.down.2, offer.down, legal,
      .inl ⟨slot, rfl⟩, pay, rfl⟩
  · rename_i absent
    obtain ⟨valid, _, after⟩ := Plan.eval_bind_ok.mp rest
    split at after <;> try contradiction
    rename_i room
    obtain ⟨g, set, final⟩ := Plan.eval_bind_ok.mp after
    obtain ⟨_, pay, eq⟩ := Plan.eval_bind_ok.mp final
    cases eq
    exact ⟨s, g, text, available.down.1, available.down.2, offer.down, legal,
      .inr ⟨absent, valid.down.1, valid.down.2, Nat.lt_of_not_ge room, set⟩, pay, rfl⟩

theorem respond_iff : (e.respond t w r).eval = .ok (f, v) ↔ e.Response t w r f v := by
  refine ⟨responded, ?_⟩
  rintro ⟨s, g, text, owner, fresh, time, legal, source, paid, rfl⟩
  have mem : r.card ∈ e.sources t w.priority := by
    rcases source with ⟨slot, _⟩ | ⟨_, turn, hand, _⟩
    · simp [sources, slot]
    · simp [sources, turn] at hand ⊢; simp [hand]
  have targets := (targets_iff ..).mpr legal
  simp only [respond, Plan.need, Bind.bind, Plan.bind, Plan.eval, owner, fresh, mem,
    requireSupport, text, time, ↓reduceDIte, true_and, Plan.eval_bind, targets]
  rcases source with ⟨slot, rfl⟩ | ⟨absent, turn, hand, room, set⟩
  · simp [slot, Pure.pure, Plan.eval_bind, Plan.eval, paid, activation]
  · rw [ite_eq_right absent]
    simp [dite_eq_left (And.intro turn hand), Nat.not_le.mpr room, Plan.eval_bind, set, paid,
      Plan.eval, Pure.pure, activation]

end NarutoCard.Edit
