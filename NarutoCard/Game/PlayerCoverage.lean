import NarutoCard.Game.ChoiceCoverage
import NarutoCard.Game.SingleCoverage
import NarutoCard.Game.SupportCoverage
import NarutoCard.Game.PassCoverage

namespace NarutoCard
variable {cfg : Config} {s : GameState}

theorem Edit.recharge_known {b : Board} {e : Edit cfg b} {t : Turn}
    (action : (e.recharge t).Covered) :
    (cfg.card (cfg.roster t.actor).leader).any CardDef.recovery = true := by
  cases card : cfg.card (cfg.roster t.actor).leader with
  | none =>
    simp [Edit.recharge, card, Plan.printed, Bind.bind, Plan.bind,
      Plan.Covered] at action
  | some d =>
    cases ability : d.recovery
    · simp [Edit.recharge, card, ability, Plan.printed, Bind.bind,
        Plan.bind, Plan.Covered] at action
    · simp [ability]

theorem Reachable.recharge_covered_iff (reach : Reachable cfg s)
    (phase : s.control = .phase .main) :
    Covered cfg s (.play s.turn.actor .recharge) ↔
      (cfg.card (cfg.roster s.turn.actor).leader).any CardDef.recovery = true := by
  refine ⟨fun known => ?_, reach.recharge_covered phase _⟩
  exact Edit.recharge_known (known.main_action phase).left

/-- Missing information can only matter for commands accepted by the
    current control point. This predicate does not evaluate a step. -/
def PlayerKnown (cfg : Config) (s : GameState) (who : Seat) (a : Action) : Prop :=
  let e := Edit.begin cfg s.board
  (Input.play who a).routed s.turn s.control = true →
    match s.control, a with
    | .phase .main, .recharge =>
      (cfg.card (cfg.roster s.turn.actor).leader).any CardDef.recovery = true
    | .phase .main, .main id cost target => e.MainKnown s.turn id cost target
    | .phase .main, .ex c x y => e.EXKnown s.turn c x y
    | .phase .main, .singleEX c x => e.SingleKnown s.turn c x
    | .phase .main, .attack src dst => e.DeclarationKnown s.turn src dst
    | .phase .main, .support r => e.ResponseKnown s.turn ⟨none, s.turn.actor, false, []⟩ r
    | .window w, .support r => e.ResponseKnown s.turn w r
    | .window w, .pass =>
      w.passed = true → 1 < w.pending.length → cfg.rulings.newestFirst.isSome = true
    | .choose p req, .answer ans => req.Known cfg s.board p ans
    | _, _ => True

theorem Reachable.player_covered_iff (reach : Reachable cfg s) (who : Seat) (a : Action) :
    Covered cfg s (.play who a) ↔ PlayerKnown cfg s who a := by
  unfold PlayerKnown
  cases route : (Input.play who a).routed s.turn s.control
  · exact iff_of_true (covered_unrouted cfg route) (by simp)
  simp only [forall_const]
  cases phase : s.control <;> simp [Input.routed, phase] at route
  case phase p =>
    cases p <;> simp at route
    cases a <;> simp at route <;> subst who
    case summon c => exact iff_of_true (reach.summon_covered phase _ c) trivial
    case set c => exact iff_of_true (reach.set_covered phase _ c) trivial
    case endMain => exact iff_of_true (reach.end_main phase).covered trivial
    case recharge => exact reach.recharge_covered_iff phase
    case main => exact reach.leader_covered_iff phase _ _ _
    case ex => exact reach.ex_covered_iff phase _ _ _
    case singleEX => exact reach.single_covered_iff phase _ _
    case support => exact reach.main_support_iff phase _
    case attack => exact reach.attack_covered_iff phase _ _
  case window w =>
    cases a <;> simp at route <;> subst who
    case support => exact reach.window_support_iff phase _
    case pass => exact reach.pass_covered_iff phase
  case choose p r =>
    cases a <;> simp at route <;> subst who
    exact reach.choice_covered_iff phase _

end NarutoCard
