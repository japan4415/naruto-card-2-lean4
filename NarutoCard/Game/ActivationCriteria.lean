import NarutoCard.Game.ActivationPayment

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board}

def RepeatAllowed (cfg : Config) : Frequency → Prop
  | .once => False
  | .unmarked => cfg.rulings.repeatUnmarked = some true
  | .repeatable => True

def CanActivate (e : Edit cfg b) (t : Turn) (id : EffectId) (cost : List CardId)
    (a : Ability) : Prop :=
  let c := (cfg.roster t.actor).leader
  (cfg.card c).bind CardDef.main = some a ∧ id = a.id ∧
    (id ∈ (e.read c).used → RepeatAllowed cfg a.frequency) ∧
    (e.board t.actor).chakra.CanPay a.cost cost

theorem activate_iff (e : Edit cfg b) (t : Turn) (id : EffectId) (cost : List CardId) :
    (∃ f effect, (e.activate t id cost).eval = .ok (f, effect)) ↔
      ∃ a, e.CanActivate t id cost a := by
  let c := (cfg.roster t.actor).leader
  cases card : (cfg.card c).bind CardDef.main with
  | none => simp [activate, CanActivate, show (cfg.roster t.actor).leader = c from rfl,
      Plan.printed, Bind.bind, Plan.bind, Plan.eval, card]
  | some a =>
    have paid : (∃ f effect, ((e.pay t.actor a.cost cost).bind fun g =>
        .give (g.status c (fun u => { u with used := id :: u.used }), a.effect)).eval =
        .ok (f, effect)) ↔ (e.board t.actor).chakra.CanPay a.cost cost := by
      rw [← pay_possible]
      simp only [Plan.eval_bind]
      cases (e.pay t.actor a.cost cost).eval <;> simp [Plan.eval]
    simp only [activate, CanActivate, show (cfg.roster t.actor).leader = c from rfl, card,
      Plan.printed, Bind.bind, Plan.bind, Plan.need, Plan.eval, Pure.pure, Option.some.injEq,
      exists_eq_left']
    by_cases same : id = a.id
    · subst id
      by_cases used : a.id ∈ (e.read c).used
      · cases frequency : a.frequency
        · simp [used, RepeatAllowed, Plan.deny, Plan.eval]
        · cases allowed : cfg.rulings.repeatUnmarked with
          | none => simp [used, RepeatAllowed, allowed, Plan.known, Plan.bind, Plan.eval]
          | some v =>
            cases v <;> simp [used, RepeatAllowed, allowed, Plan.known, Plan.bind, Plan.eval, paid]
        · simpa [used, RepeatAllowed] using paid
      · simpa [used] using paid
    · simp [same]

def ActivationKnown (e : Edit cfg b) (t : Turn) (id : EffectId) : Prop :=
  let c := (cfg.roster t.actor).leader
  ∃ a, (cfg.card c).bind CardDef.main = some a ∧
    (id = a.id → id ∈ (e.read c).used → a.frequency = .unmarked →
      cfg.rulings.repeatUnmarked.isSome = true)

theorem activate_covered_iff (e : Edit cfg b) (t : Turn) (id : EffectId) (cost : List CardId) :
    (e.activate t id cost).Covered ↔ e.ActivationKnown t id := by
  simp only [activate, ActivationKnown, Plan.printed, Bind.bind, Pure.pure]
  split
  · next a text =>
    simp only [Plan.need, Plan.bind, Plan.Covered, text, Option.some.injEq, exists_eq_left']
    apply forall_congr'
    intro _
    by_cases used : id ∈ (e.read (cfg.roster t.actor).leader).used
    · cases a.frequency <;>
        simp [used, Plan.deny, Plan.Covered, pay, Plan.need, Bind.bind, Plan.bind, Pure.pure]
      cases cfg.rulings.repeatUnmarked <;> simp [Plan.known, Plan.bind, Plan.Covered]
    · simp [used, pay, Plan.need, Bind.bind, Plan.bind, Pure.pure, Plan.Covered]
  · next text => simp [Plan.bind, Plan.Covered, text]

end NarutoCard.Edit
