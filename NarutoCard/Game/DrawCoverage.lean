import NarutoCard.Game.FixedPhases

namespace NarutoCard
variable {cfg : Config} {s : GameState} {i : Input}

/-- An unaffected opponent rules out simultaneous defeat. The action
    may still lose the game, e.g. when it draws exactly the last card. -/
theorem covered_with_survivor {e : Edit cfg s.board} {c : Control} {p : Seat}
    (demo : cfg.edition = .demo) (action : (s.actions cfg i).eval = .ok (e, c))
    (survives : defeated .demo e.board p = false)
    (valid : c.valid cfg s.afterTurn e.board = true) : Covered cfg s i := by
  have finish : ∃ d, (conclude cfg e.board c).eval = .ok d ∧
      d.valid cfg s.afterTurn e.board = true := by
    have adjudicated : ∃ d, (adjudicate cfg.edition e.board c).eval = .ok d ∧
        d.valid cfg s.afterTurn e.board = true := by
      rw [demo]
      cases p with
      | first =>
        cases h : defeated .demo e.board .second <;>
          simp [adjudicate, survives, h, Plan.eval, valid] <;> rfl
      | second =>
        cases h : defeated .demo e.board .first <;>
          simp [adjudicate, survives, h, Plan.eval, valid] <;> rfl
    cases c <;> first | exact adjudicated | exact ⟨_, rfl, valid⟩
  obtain ⟨d, done, safe⟩ := finish
  exact (Step.of_action action done safe).covered

theorem Board.live.survives {b : Board} (h : b.live) (p : Seat) :
    defeated .demo b p = false := by
  simp [defeated, exhausted, (h p).2, Nat.ne_of_gt (h p).1]

theorem Reachable.draw_covered_iff (reach : Reachable cfg s) (phase : s.control = .phase .draw) :
    Covered cfg s .auto ↔ (if s.turn.number = 1 then 1 else 2) ≤
      ((s.board s.turn.actor).zones .deck).length := by
  let e := Edit.begin cfg s.board
  let n := if s.turn.number = 1 then 1 else 2
  constructor
  · intro covered
    have live : Playing s := by intro p; simp [phase]
    have st := progress (reachable_wf reach) live (by simpa [fallback, phase] using covered)
    simp [fallback, phase] at st
    obtain ⟨t, ok⟩ := st
    have bound := (draws_possible_iff _ _).mp ⟨_, ok.demo_draw phase reach.demo⟩
    simpa [PlayerState.piles] using bound
  · intro enough
    obtain ⟨f, draw⟩ := (Edit.draw_possible e s.turn.actor n).mpr enough
    have action : (s.actions cfg .auto).eval = .ok (f, .phase .main) := by
      simp [GameState.actions, phase, Edit.automatic, reach.demo, Edition.schedule,
        Plan.known, Bind.bind, Plan.bind, Plan.eval_bind, Pure.pure, Plan.eval, Schedule.drawCount,
        show ((Edit.begin cfg s.board).draw s.turn.actor n).eval = .ok f from draw, n]
    apply covered_with_survivor (p := s.turn.actor.other) reach.demo action _ rfl
    have ne : s.turn.actor.other ≠ s.turn.actor := by cases s.turn.actor <;> decide
    have before := (reach.live (by rw [phase]; rfl)).survives s.turn.actor.other
    rw [(Edit.draw_effect draw).2]
    simpa [defeated, exhausted, Board.set, ne, e, Edit.begin] using before

theorem Reachable.draw_short (reach : Reachable cfg s) (phase : s.control = .phase .draw)
    (short : ((s.board s.turn.actor).zones .deck).length <
      (if s.turn.number = 1 then 1 else 2)) :
    step cfg s .auto = .unresolved "deck exhaustion during draw" := by
  simp [step, rules, GameState.actions, phase, Edit.automatic, reach.demo, Edition.schedule,
    Plan.known, Bind.bind, Plan.bind, Plan.eval, Edit.draw, Edit.begin, Schedule.drawCount,
    Nat.not_le.mpr short]

theorem Reachable.draw_covered (reach : Reachable cfg s) (phase : s.control = .phase .draw)
    (enough : (if s.turn.number = 1 then 1 else 2) ≤ ((s.board s.turn.actor).zones .deck).length)
    (i : Input) : Covered cfg s i := by
  cases i with
  | auto => exact (reach.draw_covered_iff phase).mpr enough
  | play p a => exact covered_unrouted cfg (by cases a <;> rw [phase] <;> rfl)

end NarutoCard
