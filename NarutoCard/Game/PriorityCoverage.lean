import NarutoCard.Game.DeclarationCoverage

namespace NarutoCard
variable {cfg : Config} {s : GameState} {b : Board} {a : Attack}

/-- The test runs after any on-attack modification. -/
def Edit.NeedsPriority (e : Edit cfg b) (t : Turn) (a : Attack) : Prop :=
  ∃ p, e.candidate t ⟨some a, p, false, []⟩ = true

theorem Edit.attack_live (e : Edit cfg b) (a : Attack) (alive : e.board.live) :
    (e.attackEffect a).board.live := by
  intro p
  have before := alive p
  simp only [attackEffect]
  split
  · exact before
  · split
    · exact before
    · by_cases h : p = a.source.id.owner <;>
        simpa [addPower, status, info, Info.modify, Board.set, h] using before

theorem Reachable.declared_covered_iff (reach : Reachable cfg s) (phase : s.control = .declared a) :
    Covered cfg s .auto ↔
      (((Edit.begin cfg s.board).attackEffect a).NeedsPriority s.turn a →
        cfg.rulings.defenderFirst.isSome = true) := by
  let f := (Edit.begin cfg s.board).attackEffect a
  have live : f.board.live := Edit.attack_live _ _ (reach.live (by rw [phase]; rfl))
  have valid := (reachable_wf reach).2
  simp [phase, Control.valid, Control.aligned, Control.ids, Control.activations] at valid
  have bit : f.NeedsPriority s.turn a ↔
      (f.candidate s.turn ⟨some a, .first, false, []⟩ ||
       f.candidate s.turn ⟨some a, .second, false, []⟩) = true := by
    simp only [Edit.NeedsPriority, Bool.or_eq_true]
    constructor
    · rintro ⟨p, h⟩; cases p <;> simp [h]
    · rintro (h | h)
      · exact ⟨.first, h⟩
      · exact ⟨.second, h⟩
  rw [bit]
  have act : (s.actions cfg .auto).eval =
      ((f.openWindow s.turn a).bind fun c => .give (f, c)).eval := by
    simp [GameState.actions, phase, Edit.automatic, Bind.bind, Pure.pure, f]
  by_cases need : (f.candidate s.turn ⟨some a, .first, false, []⟩ ||
       f.candidate s.turn ⟨some a, .second, false, []⟩) = true
  · cases rule : cfg.rulings.defenderFirst with
    | none =>
      simp [need]
      apply not_covered_iff.mpr
      left
      refine ⟨"first response", ?_⟩
      simp [step, rules, Bind.bind, Plan.eval_bind, act, Edit.openWindow, need, rule,
        Plan.known, Plan.eval]
    | some v =>
      refine iff_of_true ?_ (fun _ => rfl)
      have ok : (s.actions cfg .auto).eval = .ok (f, .window
          { attack := some a, priority := if v then s.turn.actor.other else s.turn.actor }) := by
        rw [act]
        simp [Edit.openWindow, need, rule, Plan.known, Bind.bind, Pure.pure, Plan.bind, Plan.eval]
      exact (Step.of_live_action ok live (by
        simp [Control.valid, Control.aligned, Control.ids, Control.activations, Queue.ids,
          GameState.afterTurn, phase, valid.1]
        exact valid.2)).covered
  · have ok : (s.actions cfg .auto).eval = .ok (f, .combat a) := by
      rw [act]
      simp [Edit.openWindow, need, Pure.pure, Plan.bind, Plan.eval]
    exact iff_of_true (Step.of_live_action ok live (by
      simp [Control.valid, Control.aligned, Control.ids, Control.activations,
        GameState.afterTurn, phase, valid.1]
      exact valid.2)).covered (fun h => False.elim (need h))

end NarutoCard
