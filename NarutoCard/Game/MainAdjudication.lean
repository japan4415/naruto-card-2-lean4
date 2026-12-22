import NarutoCard.Game.PlayerCoverage

namespace NarutoCard
variable {cfg : Config} {s : GameState}

/-- On a reachable main phase, checking the action itself suffices.
    Neither adjudication nor the final control check adds a gap. -/
theorem Reachable.covered_of_main (reach : Reachable cfg s)
    (phase : s.control = .phase .main) {a : Action}
    (act : ((Edit.begin cfg s.board).mainAction s.turn a).Covered) :
    Covered cfg s (.play s.turn.actor a) := by
  have hb := (reachable_wf reach).1
  cases a with
  | summon c => exact reach.summon_covered phase _ c
  | set c => exact reach.set_covered phase _ c
  | endMain => exact (reach.end_main phase).covered
  | answer _ | pass => exact covered_unrouted cfg (by rw [phase]; simp [Input.routed])
  | recharge => exact reach.recharge_covered phase _ (Edit.recharge_known act.left)
  | main id cost target =>
    exact (reach.leader_covered_iff phase id cost target).mpr
      ((Edit.useMain_covered_iff hb ..).mp act)
  | ex c x y =>
    exact (reach.ex_covered_iff phase c x y).mpr ((Edit.playEX_covered_iff ..).mp act)
  | singleEX c x =>
    exact (reach.single_covered_iff phase c x).mpr ((Edit.playSingle_covered_iff hb ..).mp act)
  | attack src dst =>
    exact reach.attack_covered phase _ src dst ((Edit.declare_covered_iff ..).mp act.left)
  | support r =>
    exact (reach.main_support_iff phase r).mpr
      ((Edit.respond_covered_iff hb reach.demo ..).mp act.left)

end NarutoCard
