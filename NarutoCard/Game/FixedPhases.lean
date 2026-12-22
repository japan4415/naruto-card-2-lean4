import NarutoCard.Game.Routing

namespace NarutoCard
variable {cfg : Config} {s : GameState}

theorem Reachable.refresh_step (reach : Reachable cfg s) (atPhase : s.control = .phase .refresh) :
    Step cfg s .auto ⟨((Edit.begin cfg s.board).refresh s.turn.actor).board,
      s.turn, .phase .draw⟩ := by
  let e := (Edit.begin cfg s.board).refresh s.turn.actor
  have action : (s.actions cfg .auto).eval = .ok (e, .phase .draw) := by
    simp [GameState.actions, atPhase, Edit.automatic, Pure.pure, Plan.eval, e]
  have alive : e.board.live := by
    intro p
    have before := reach.live (by rw [atPhase]; rfl) p
    by_cases hp : p = s.turn.actor <;>
      simpa [e, Edit.refresh, Edit.info, Edit.begin, Board.set, hp] using before
  have st := Step.of_live_action action alive rfl
  simpa [GameState.afterTurn, atPhase, Phase.advance] using st

theorem Reachable.end_main (reach : Reachable cfg s) (atPhase : s.control = .phase .main) :
    Step cfg s (.play s.turn.actor .endMain) ⟨s.board, s.turn, .phase .endTurn⟩ := by
  have action : (s.actions cfg (.play s.turn.actor .endMain)).eval =
      .ok (Edit.begin cfg s.board, .phase .endTurn) := by
    simp [GameState.actions, atPhase, Edit.play, Edit.mainAction, Plan.need, Control.player,
      Bind.bind, Pure.pure, Plan.bind, Plan.eval]
  have st := Step.of_live_action action (reach.live (by rw [atPhase]; rfl)) rfl
  simpa [GameState.afterTurn, atPhase, Phase.advance, Edit.begin] using st

theorem Reachable.end_turn (reach : Reachable cfg s) (atPhase : s.control = .phase .endTurn) :
    Step cfg s .auto ⟨(Edit.begin cfg s.board).finishTurn.board,
      s.turn.next, .phase .refresh⟩ := by
  let e := (Edit.begin cfg s.board).finishTurn
  have action : (s.actions cfg .auto).eval = .ok (e, .phase .refresh) := by
    simp [GameState.actions, atPhase, Edit.automatic, Pure.pure, Plan.eval, e]
  have alive : e.board.live := by
    intro p
    have before := reach.live (by rw [atPhase]; rfl) p
    cases p <;> exact before
  have st := Step.of_live_action action alive rfl
  simpa [GameState.afterTurn, atPhase, Phase.advance] using st

theorem Reachable.refresh_covered (reach : Reachable cfg s) (atPhase : s.control = .phase .refresh)
    (i : Input) : Covered cfg s i := by
  cases i with
  | auto => exact (reach.refresh_step atPhase).covered
  | play p a => exact covered_unrouted cfg (by cases a <;> rw [atPhase] <;> rfl)

theorem Reachable.end_turn_covered (reach : Reachable cfg s) (atPhase : s.control = .phase .endTurn)
    (i : Input) : Covered cfg s i := by
  cases i with
  | auto => exact (reach.end_turn atPhase).covered
  | play p a => exact covered_unrouted cfg (by cases a <;> rw [atPhase] <;> rfl)

end NarutoCard
