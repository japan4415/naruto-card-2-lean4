import NarutoCard.Game.Plan

open NarutoCard

private def cost (n : Nat) (o : Option Nat) : Plan Nat := do
  let _ ← Plan.need (n ≤ 5) "cost"
  let max ← Plan.known o "limit"
  let _ ← Plan.need (n ≤ max) "available"
  return max - n

example : (cost 6 none).Covered := by
  intro h
  exact False.elim (by change 6 ≤ 5 at h; omega)
example : (cost 6 none).Rejects "cost" := Plan.eval_illegal.mp rfl
example : (cost 1 none).eval = .unresolved "limit" := rfl
example : (cost 1 (some 0)).Rejects "available" := Plan.eval_illegal.mp rfl
example : (cost 1 (some 5)).Allows 4 := Plan.eval_ok.mp rfl
example : (Plan.printed (α := Nat) none "DMG").eval = .unsupported "DMG" := rfl
