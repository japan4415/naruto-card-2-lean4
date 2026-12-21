import Std

namespace NarutoCard
variable {S I : Type}

/-- Finite, ordered traces, with no assumption of termination. -/
inductive Run (step : S → I → S → Prop) : S → List I → S → Prop where
  | nil (s) : Run step s [] s
  | cons {s t u i is} :
      step s i t → Run step t is u → Run step s (i :: is) u

theorem run_preserves {step : S → I → S → Prop} {inv : S → Prop}
    (keep : ∀ {s i t}, inv s → step s i t → inv t)
    {s u : S} {is : List I} (run : Run step s is u) (hs : inv s) : inv u := by
  induction run with
  | nil => exact hs
  | cons h _ ih => exact ih (keep hs h)

end NarutoCard
