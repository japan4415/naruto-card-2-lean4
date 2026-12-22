import NarutoCard.Game.RecordCriteria

namespace NarutoCard

theorem Run.replay_append {cfg : Config} {s a : GameState} {xs : List Input}
    (path : Run (Step cfg) s xs a) (ys : List Input) :
    replay cfg s (xs ++ ys) = replay cfg a ys := by
  induction path with
  | nil => rfl
  | cons h _ ih => rw [List.cons_append, replay, step_complete h]; exact ih

namespace Record
variable {r : Record} {xs ys : List Input} {a : GameState} {i : Input}

/-- A suffix cannot change the reason reported at the first unsuccessful input. -/
theorem failure_at (eq : r.inputs = xs ++ i :: ys)
    (prior : ({ r with inputs := xs } : Record).run = .ok a)
    (fail : ¬ (i.Known r.config a ∧ (rules r.config a i).Premises)) :
    r.run = step r.config a i := by
  obtain ⟨s, start, path⟩ := record_spec.mp prior
  have reach := reachable prior
  change Run (Step r.config) s xs a at path
  rw [Record.run, init_spec.mpr start, eq]
  change replay r.config s (xs ++ i :: ys) = _
  rw [path.replay_append, replay]
  cases h : step r.config a i with
  | ok u => exact False.elim (fail ((reach.step_iff_known i).mp ⟨u, step_sound h⟩))
  | _ => rfl

theorem first_failure (start : ∃ s, Init r.config r.setup s)
    (failed : ¬ ∃ u, r.run = .ok u) :
    ∃ xs i ys a, r.inputs = xs ++ i :: ys ∧
      ({ r with inputs := xs } : Record).run = .ok a ∧ Reachable r.config a ∧
      r.run = step r.config a i ∧
      ((∃ reason, Reject r.config a i reason) ∨ ¬ i.Known r.config a) := by
  have missing := mt ready_iff.mp failed
  unfold Ready at missing
  simp only [start, true_and, Classical.not_forall] at missing
  obtain ⟨xs, i, ys, a, eq, prior, fail⟩ := missing
  have reach := reachable prior
  refine ⟨xs, i, ys, a, eq, prior, reach, failure_at eq prior fail, ?_⟩
  by_cases known : i.Known r.config a
  · exact Or.inl ((covered_iff.mp ((reach.covered_iff_known i).mpr known)).resolve_left
      (mt (reach.step_iff_known i).mp fail))
  · exact Or.inr known

end Record
end NarutoCard
