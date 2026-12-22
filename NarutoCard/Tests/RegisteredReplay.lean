import NarutoCard.Tests.Boundaries
import NarutoCard.Game.RecordFailure

namespace NarutoCard.Fixture.Paths

/-- Keep the opening and the whole successful prefix. Replacing the
    marked input gives a known violation independent of the suffix. -/
theorem registered_replay {n : CardNo} (h : n ∈ Cards.observed.map Cards.Entry.number) :
    ∃ x ∈ paths, x.number = n ∧ x.Valid ∧ x.whole.Ready ∧
      ∃ s i reason, x.prior.run = .ok s ∧
        variation x.prior.config s x.action = some (i, reason) ∧
        i.Known x.prior.config s ∧ ¬ (rules x.prior.config s i).Premises ∧
        ∀ tail, ({ x.prior with inputs := x.prior.inputs ++ i :: tail } : Record).run =
          .illegal reason := by
  obtain ⟨x, hx, number, valid, s, i, reason, prior, reach, _, change, _, covered, bad, _⟩ :=
    registered_boundary h
  obtain ⟨u, ok, _⟩ := valid.complete_record
  have violation : ¬ (rules x.prior.config s i).Premises := fun p => p.no_reject bad
  refine ⟨x, hx, number, valid, Record.ready_iff.mpr ⟨u, ok⟩, s, i, reason, prior, change,
    (reach.covered_iff_known i).mp covered, violation, ?_⟩
  intro tail
  exact (Record.failure_at
    (r := { x.prior with inputs := x.prior.inputs ++ i :: tail })
    (xs := x.prior.inputs) (i := i) (ys := tail)
    rfl prior (fun h => violation h.2)).trans (reject_iff.mp bad)

end NarutoCard.Fixture.Paths
