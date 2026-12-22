import NarutoCard.Game.CompleteAction

namespace NarutoCard

theorem Plan.Covered.left {α β : Type} {p : Plan α} {f : α → Plan β}
    (known : (p.bind f).Covered) : p.Covered := by
  induction p with
  | give => trivial
  | check _ _ _ ih => exact fun hp => ih hp (known hp)
  | _ => contradiction

namespace Edit
variable {cfg : Config} {b : Board}

/-- The ordering of modifiers matters only when both are present. -/
def PowerKnown (e : Edit cfg b) (c : CardId) : Prop :=
  ((cfg.card c).bind CardDef.offense).isSome = true ∧
    ((e.read c).doubled = true → (e.read c).bonus ≠ 0 →
      cfg.rulings.addBeforeDouble.isSome = true)

theorem offense_covered_iff (e : Edit cfg b) (c : CardId) :
    (e.offense c).Covered ↔ e.PowerKnown c := by
  cases stats : (cfg.card c).bind CardDef.offense with
  | none => simp [PowerKnown, offense, stats, Plan.printed, Bind.bind, Plan.bind, Plan.Covered]
  | some a =>
    cases double : (e.read c).doubled <;>
      by_cases bonus : (e.read c).bonus = 0 <;>
      simp [PowerKnown, offense, stats, Plan.printed, Bind.bind, Pure.pure, Plan.bind,
        Plan.Covered, double, bonus]
    cases cfg.rulings.addBeforeDouble <;> simp [Plan.known, Plan.bind, Plan.Covered]

def HasteKnown (e : Edit cfg b) (c : CardId) : Prop :=
  (e.read c).muted = false ∧ ∃ d, cfg.card c = some d ∧
    (∀ n, d.hasteAt = some (n + 1) → e.PowerKnown c)

theorem haste_covered_iff (e : Edit cfg b) (c : CardId) :
    (e.haste c).Covered ↔ e.HasteKnown c := by
  cases muted : (e.read c).muted
  · cases defn : cfg.card c with
    | none => simp [HasteKnown, haste, muted, defn, Plan.printed, Bind.bind, Plan.bind, Plan.Covered]
    | some d =>
      cases req : d.hasteAt with
      | none => simp [HasteKnown, haste, muted, defn, req, Plan.printed, Bind.bind, Pure.pure, Plan.bind, Plan.Covered]
      | some n =>
        cases n with
        | zero => simp [HasteKnown, haste, muted, defn, req, Plan.printed, Bind.bind, Pure.pure, Plan.bind, Plan.Covered]
        | succ n =>
          simp [HasteKnown, haste, muted, defn, req, Plan.printed, Bind.bind, Pure.pure, Plan.bind]
          constructor
          · intro h
            exact (offense_covered_iff e c).mp (Plan.Covered.left h)
          · intro h
            apply ((offense_covered_iff e c).mpr h).bind
            intro _ _; trivial
  · simp [HasteKnown, haste, muted, Plan.Covered]

end Edit
end NarutoCard
