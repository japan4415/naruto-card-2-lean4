module

public import Std

@[expose] public section

namespace NarutoCard
variable {S I : Type}

/-- Finite, ordered traces, with no assumption of termination. -/
inductive Run (step : S → I → S → Prop) : S → List I → S → Prop where
  | nil (s) : Run step s [] s
  | cons {s t u i is} :
      step s i t → Run step t is u → Run step s (i :: is) u

theorem Run.append {step : S → I → S → Prop}
    {s t u : S} {xs ys : List I} (a : Run step s xs t) (b : Run step t ys u) :
    Run step s (xs ++ ys) u := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h (ih b)

/-- Expose a particular input and the states on both sides without
    assuming that its suffix is executable on any other state. -/
theorem Run.atInput {step : S → I → S → Prop} {s u : S}
    {xs ys : List I} {i : I} (path : Run step s (xs ++ i :: ys) u) :
    ∃ a b, Run step s xs a ∧ step a i b ∧ Run step b ys u := by
  induction xs generalizing s with
  | nil =>
    cases path with
    | cons h rest => exact ⟨_, _, .nil _, h, rest⟩
  | cons x xs ih =>
    cases path with
    | cons h tail =>
      obtain ⟨a, b, before, st, after⟩ := ih tail
      exact ⟨a, b, .cons h before, st, after⟩

theorem run_preserves {step : S → I → S → Prop} {inv : S → Prop}
    (keep : ∀ {s i t}, inv s → step s i t → inv t)
    {s u : S} {is : List I} (run : Run step s is u) (hs : inv s) : inv u := by
  induction run with
  | nil => exact hs
  | cons h _ ih => exact ih (keep hs h)

end NarutoCard
