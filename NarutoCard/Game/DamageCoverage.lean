import NarutoCard.Game.DeclarationCoverage
import NarutoCard.Rules.CombatProof

namespace NarutoCard
variable {cfg : Config} {b : Board}

namespace Edit

def DamageKnown (e : Edit cfg b) (src dst : CardId) : Prop :=
  if dst = (cfg.roster dst.owner).leader then
    ((cfg.card src).bind CardDef.offense).isSome = true
  else e.PowerKnown src ∧ ((cfg.card dst).bind CardDef.hp).isSome = true

theorem damage_covered_iff (e : Edit cfg b) (src dst : CardId) :
    (e.applyDamage src dst).Covered ↔ e.DamageKnown src dst := by
  simp only [applyDamage, DamageKnown, Bind.bind, Pure.pure]
  split
  · cases (cfg.card src).bind CardDef.offense <;>
      simp [Plan.printed, Plan.bind, Plan.Covered]
  · have hitKnown (d : Nat) : (e.hit dst d).Covered ↔
        ((cfg.card dst).bind CardDef.hp).isSome = true := by
      simp only [hit, Bind.bind, Pure.pure]
      cases (cfg.card dst).bind CardDef.hp <;>
        simp [Plan.printed, Plan.bind, Plan.Covered]
      split
      · exact move_covered _ _ _ _ _
      · trivial
    constructor
    · intro h
      refine ⟨(offense_covered_iff ..).mp h.left, ?_⟩
      rcases Plan.decides h.left with ⟨stats, ok⟩ | ⟨_, bad⟩
      · exact (hitKnown _).mp (h.right (Plan.eval_ok.mp ok))
      · exact False.elim ((e.offense_premises src).no_reject (Plan.eval_illegal.mp bad))
    · rintro ⟨stats, hp⟩
      apply ((offense_covered_iff ..).mpr stats).bind
      intro _ _
      exact (hitKnown _).mpr hp

def CombatKnown (e : Edit cfg b) (a : Attack) : Prop :=
  let src := a.source.id
  let dst := a.target.id
  a.stopped = false →
    e.present src.owner src = true ∧ e.present dst.owner dst = true ∧
    e.ref src = a.source ∧ e.ref dst = a.target ∧
    (a.usedHaste = true → (e.haste src).Allows true) ∧ e.DamageKnown src dst

theorem resolve_covered_iff (e : Edit cfg b) (a : Attack) :
    (e.resolve a).Covered ↔ e.CombatKnown a := by
  simp only [resolve, CombatKnown, Bind.bind, Pure.pure]
  cases a.stopped
  · simp only [Bool.false_eq_true, ↓reduceIte, forall_const]
    split
    · next gone =>
      simp at gone
      refine iff_of_false (fun h => h) ?_
      rintro ⟨src, dst, left, right, _⟩
      simp [src, dst, left, right] at gone
    · next here =>
      simp at here
      obtain ⟨⟨⟨src, dst⟩, left⟩, right⟩ := here
      simp only [src, dst, left, right, true_and]
      cases a.usedHaste
      · simp [damage_covered_iff]
      · simp only [↓reduceIte, forall_const]
        constructor
        · intro h
          rcases Plan.decides h.left with ⟨rush, ok⟩ | ⟨_, bad⟩
          · have rest := h.right (Plan.eval_ok.mp ok)
            cases rush
            · contradiction
            · exact ⟨Plan.eval_ok.mp ok, (damage_covered_iff ..).mp rest⟩
          · exact False.elim ((e.haste_premises _).no_reject (Plan.eval_illegal.mp bad))
        · rintro ⟨rush, known⟩
          apply rush.covered.bind
          intro value ok
          rw [Plan.eval_ok.mpr rush] at ok
          cases ok
          exact (damage_covered_iff ..).mpr known
  · simp [Plan.Covered]

end Edit
end NarutoCard
