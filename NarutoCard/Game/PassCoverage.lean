import NarutoCard.Game.QueueReady
import NarutoCard.Game.Routing

namespace NarutoCard
variable {cfg : Config} {s : GameState} {w : Window}

/-- Only a *second* pass with multiple activations needs an order. -/
theorem Reachable.pass_covered_iff (reach : Reachable cfg s) (phase : s.control = .window w) :
    Covered cfg s (.play w.priority .pass) ↔
      (w.passed = true → 1 < w.pending.length → cfg.rulings.newestFirst.isSome = true) := by
  have valid := (reachable_wf reach).2
  rw [phase] at valid
  have act : (s.actions cfg (.play w.priority .pass)).eval =
      ((w.pass cfg.rulings).bind fun c => .give (Edit.begin cfg s.board, c)).eval := by
    simp [GameState.actions, phase, Edit.play, Control.player, Plan.need, Pure.pure,
      Bind.bind, Plan.bind, Plan.eval]
  have finish (c : Control) (pass : (w.pass cfg.rulings).eval = .ok c)
      (safe : c.valid cfg s.turn s.board = true) : Covered cfg s (.play w.priority .pass) := by
    rw [Plan.eval_bind, pass] at act
    have after : s.afterTurn = s.turn := by simp [GameState.afterTurn, phase]
    exact (Step.of_live_action (e := Edit.begin cfg s.board) (c := c) act
      (reach.live (by rw [phase]; rfl)) (by rw [after]; exact safe)).covered
  cases passed : w.passed with
  | false => exact iff_of_true (finish _ (first_pass _ w passed) valid) (by simp)
  | true =>
    have ready := Window.ready valid
    by_cases few : w.pending.length ≤ 1
    · refine iff_of_true (finish _ ?_ ready.next) (by simp [Nat.not_lt.mpr few])
      simp [Window.pass, passed, Window.close, few, Bind.bind, Plan.bind, Pure.pure, Plan.eval]
    · cases ord : cfg.rulings.newestFirst with
      | none =>
        simp [Nat.lt_of_not_ge few]
        apply not_covered_iff.mpr
        left
        refine ⟨"multiple support resolution order", ?_⟩
        simp [step, rules, Bind.bind, Plan.eval_bind, act, Window.pass, passed,
          Window.close, few, Plan.known, ord, Plan.eval]
      | some newest =>
        refine iff_of_true ?_ (by simp)
        have order : w.pending.Perm (if newest then w.pending else w.pending.reverse) := by
          split
          · exact List.Perm.refl _
          · exact (List.reverse_perm _).symm
        apply finish _ _ (ready.perm order).next
        simp [Window.pass, passed, Window.close, few, Plan.known, ord, Bind.bind,
          Plan.bind, Pure.pure, Plan.eval]

end NarutoCard
