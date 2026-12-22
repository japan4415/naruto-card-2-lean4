import NarutoCard.Game.InputCoverage

namespace NarutoCard.Record

/-- Check the opening and each next input after a successful prefix.
    No success assumption is needed for the remaining suffix. -/
def Ready (r : Record) : Prop :=
  (∃ s, Init r.config r.setup s) ∧
    ∀ xs i ys a, r.inputs = xs ++ i :: ys →
      ({ r with inputs := xs } : Record).run = .ok a →
        i.Known r.config a ∧ (rules r.config a i).Premises

variable {r : Record}

theorem ready_iff : r.Ready ↔ ∃ u, r.run = .ok u := by
  constructor
  · rintro ⟨⟨s, start⟩, valid⟩
    suffices finish : ∀ ys xs a, r.inputs = xs ++ ys →
        Run (Step r.config) s xs a → ∃ u, r.run = .ok u from
      finish r.inputs [] s rfl (.nil _)
    intro ys
    induction ys with
    | nil =>
      intro xs a eq path
      rw [List.append_nil] at eq
      exact ⟨a, record_spec.mpr ⟨s, start, eq.symm ▸ path⟩⟩
    | cons i ys ih =>
      intro xs a eq path
      have prior : ({ r with inputs := xs } : Record).run = .ok a :=
        record_spec.mpr ⟨s, start, path⟩
      have reach := reachable prior
      obtain ⟨b, st⟩ := (reach.step_iff_known i).mpr (valid xs i ys a eq prior)
      exact ih (xs ++ [i]) b (by simpa using eq) (path.append (.cons st (.nil _)))
  · rintro ⟨u, ok⟩
    obtain ⟨s, start, _⟩ := record_spec.mp ok
    refine ⟨⟨s, start⟩, ?_⟩
    intro xs i ys a eq prior
    obtain ⟨b, t, pre, reach, _, st, _⟩ := covered_inputs ok xs i ys eq
    have same := Outcome.ok.inj (prior.symm.trans pre)
    subst a
    exact (reach.step_iff_known i).mp ⟨t, st⟩

end NarutoCard.Record
