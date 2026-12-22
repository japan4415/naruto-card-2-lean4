import NarutoCard.Game.ResponseSpec
import NarutoCard.Game.QueueReady

namespace NarutoCard
variable {cfg : Config} {b : Board} {e f : Edit cfg b} {w : Window}
    {t : Turn} {r : Reply} {v : Window}

theorem Activation.committed_iff {a : Activation} :
    a.committed b = true ↔ a.reply.card ∈ (b a.reply.card.owner).zones .support ∧
      ∀ c ∈ a.reply.cost, (b a.reply.card.owner).chakra.face c = some .down := by
  simp [committed]

namespace Edit

theorem Response.payment (h : e.Response t w r f v) :
    ∃ s, (cfg.card r.card).bind CardDef.support = some s ∧ r.card.owner = w.priority ∧
      w.pending.all (fun a => a.reply.card != r.card) = true ∧
      e.TargetsLegal w r s.targets ∧ v = w.after (e.activation w r s) ∧
      (e.board w.priority).chakra.CanPay s.cost r.cost ∧
      f.board w.priority.other = e.board w.priority.other ∧
      (f.board w.priority).zones .deck = (e.board w.priority).zones .deck ∧
      (f.board w.priority).info = (e.board w.priority).info ∧
      (e.activation w r s).committed f.board = true ∧
      ∀ a : Activation, a.committed e.board = true → a.committed f.board = true := by
  obtain ⟨s, g, text, owner, fresh, _, targets, source, pay, eq⟩ := h
  obtain ⟨payment, zones, info, _, other⟩ := pay_spec.mp pay
  have faces := Chakra.pay_faces payment
  have ne : w.priority.other ≠ w.priority := by cases w.priority <;> decide
  have placed :
      (g.board w.priority).chakra = (e.board w.priority).chakra ∧
      (g.board w.priority).info = (e.board w.priority).info ∧
      (g.board w.priority).zones .deck = (e.board w.priority).zones .deck ∧
      g.board w.priority.other = e.board w.priority.other ∧
      r.card ∈ (g.board w.priority).zones .support ∧
      (e.board w.priority).zones .support ⊆ (g.board w.priority).zones .support := by
    rcases source with ⟨slot, rfl⟩ | ⟨_, _, _, _, set⟩
    · simp [slot]
    · simp [(set_effect set).1, Board.set, Zones.transfer, ne]
  obtain ⟨chakra, same, deck, opp, slot, sub⟩ := placed
  have valid := (Chakra.pay_spec.mp payment).1
  rw [chakra] at valid
  refine ⟨s, text, owner, fresh, targets, eq, valid, (other _ ne).trans opp,
    by rw [zones, deck], info.trans same, ?_, ?_⟩
  · rw [Activation.committed_iff]
    simp only [activation, owner, zones]
    exact ⟨slot, fun c mem => by simp [faces, mem]⟩
  · intro a old
    by_cases own : a.reply.card.owner = w.priority
    · rw [Activation.committed_iff, own] at old ⊢
      rw [zones]
      refine ⟨sub old.1, fun c mem => ?_⟩
      rw [faces]
      split <;> simp [chakra, old.2 c mem]
    · have side : a.reply.card.owner = w.priority.other := by
        revert own
        cases a.reply.card.owner <;> cases w.priority <;> decide
      rw [Activation.committed_iff, side] at old ⊢
      rwa [other _ ne, opp]

end Edit
end NarutoCard
