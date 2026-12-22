import NarutoCard.Game.TargetCriteria
import NarutoCard.Game.LeaderCoverage

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board}

def ResponseKnown (e : Edit cfg b) (t : Turn) (w : Window) (r : Reply) : Prop :=
  let p := w.priority
  (r.card.owner = p ∧ w.pending.all (fun a => a.reply.card != r.card) = true) →
    r.card ∈ e.sources t p →
    ∀ s, (cfg.card r.card).bind CardDef.support = some s → e.offer t w s = true →
      e.TargetsLegal w r s.targets → r.card ∉ (e.board p).zones .support →
      ((e.board p).zones .support).length < 5

theorem source_present (e : Edit cfg b) (t : Turn) (p : Seat) (c : CardId)
    (mem : c ∈ e.sources t p) :
    c ∈ (e.board p).zones .support ∨ (p = t.actor ∧ c ∈ (e.board p).zones .hand) := by
  by_cases h : p = t.actor <;> simpa [sources, h] using mem

theorem respond_covered_iff (hb : Board.OK cfg b) (demo : cfg.edition = .demo)
    (e : Edit cfg b) (t : Turn) (w : Window) (r : Reply) :
    (e.respond t w r).Covered ↔ e.ResponseKnown t w r := by
  simp only [respond, ResponseKnown, Plan.need, Bind.bind, Plan.bind, Plan.Covered]
  apply forall_congr'
  intro _
  apply forall_congr'
  intro mem
  have source := source_present _ _ _ _ mem
  have side := e.keep hb w.priority
  have registered : r.card ∈ (cfg.roster w.priority).all := by
    rcases source with slot | hand
    · exact side.registered slot
    · exact side.registered hand.2
  obtain ⟨d, card⟩ := side.1.defined registered
  cases ability : d.support with
  | none => simp [requireSupport, card, ability, Plan.deny, Plan.bind, Plan.Covered]
  | some s =>
    simp only [requireSupport, card, Option.bind_some, ability, Plan.bind, Plan.Covered,
      Option.some.injEq, forall_eq']
    apply forall_congr'
    intro _
    rw [Plan.covered_bind_iff]
    have unit (P : Unit → Prop) : (∀ a, P a) ↔ P () := ⟨fun h => h (), fun h _ => h⟩
    simp only [targets_covered, true_and, unit, targets_iff]
    apply forall_congr'
    intro _
    by_cases slot : r.card ∈ (e.board w.priority).zones .support
    · simp [slot, Pure.pure, Plan.bind, pay, Plan.need, Bind.bind, Plan.Covered]
    · have hand := source.resolve_left slot
      rw [ite_eq_right slot]
      by_cases full : ((e.board w.priority).zones .support).length ≥ 5
      · exact iff_of_false (fun h => by simpa [full, Plan.Covered] using h hand)
          (fun h => Nat.not_lt.mpr full (h slot))
      · refine iff_of_true ?_ (fun _ => Nat.lt_of_not_ge full)
        intro _
        rw [ite_eq_right full]
        apply (set_covered e hb demo w.priority r.card).bind
        intro f _
        simp [pay, Plan.need, Bind.bind, Pure.pure, Plan.bind, Plan.Covered]

end NarutoCard.Edit
