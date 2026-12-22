import NarutoCard.Game.Step
import NarutoCard.Game.Premises

namespace NarutoCard

theorem Plan.Rejects.covered {α : Type} {p : Plan α} {r : String}
    (h : p.Rejects r) : p.Covered := by
  induction h with
  | here no => exact fun h => False.elim (no h)
  | later _ _ ih => exact fun _ => ih

variable {cfg : Config} {s : GameState} {i : Input} {r : String}

theorem Reject.covered (h : Reject cfg s i r) : Covered cfg s i :=
  Plan.Rejects.covered h

theorem reject_iff : Reject cfg s i r ↔ step cfg s i = .illegal r :=
  ⟨fun bad => by rw [step, Plan.eval_illegal.mpr bad], illegal_sound⟩

theorem covered_iff : Covered cfg s i ↔
    (∃ t, Step cfg s i t) ∨ (∃ msg, Reject cfg s i msg) := by
  constructor
  · intro covered
    rcases covered_decides covered with ⟨t, ok⟩ | ⟨msg, bad⟩
    · exact .inl ⟨t, step_sound ok⟩
    · exact .inr ⟨msg, illegal_sound bad⟩
  · rintro (⟨_, ok⟩ | ⟨_, bad⟩)
    · exact ok.covered
    · exact bad.covered

theorem not_covered_iff : ¬ Covered cfg s i ↔
    (∃ q, step cfg s i = .unresolved q) ∨ (∃ m, step cfg s i = .unsupported m) := by
  constructor
  · intro gap
    cases h : step cfg s i with
    | ok t => exact False.elim (gap (step_sound h).covered)
    | illegal msg => exact False.elim (gap (illegal_sound h).covered)
    | unresolved q => exact .inl ⟨q, rfl⟩
    | unsupported m => exact .inr ⟨m, rfl⟩
  · rintro (⟨_, h⟩ | ⟨_, h⟩) covered <;>
      rcases covered_decides covered with ⟨_, ok⟩ | ⟨_, bad⟩ <;> simp_all

theorem Plan.Allows.premises {α : Type} {p : Plan α} {a : α}
    (h : p.Allows a) : p.Premises := by
  induction h with
  | give => trivial
  | check hp _ ih => exact ⟨hp, fun _ => ih⟩

/-- Having all mandatory premises is not enough while a ruling is missing. -/
theorem can_step_iff : (∃ t, Step cfg s i t) ↔
    Covered cfg s i ∧ (rules cfg s i).Premises := by
  constructor
  · rintro ⟨t, st⟩
    refine ⟨st.covered, ?_⟩
    cases st with | rule _ ok => exact ok.premises
  · rintro ⟨covered, pre⟩
    rcases covered_iff.mp covered with ok | ⟨_, bad⟩
    · exact ok
    · exact False.elim (pre.no_reject bad)

end NarutoCard
