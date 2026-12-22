import NarutoCard.Game.MainCoverage

namespace NarutoCard
variable {cfg : Config} {b : Board} {s : GameState}

theorem PlayerState.OK.registered {p : Seat} {side : PlayerState} {k : Zone} {c : CardId}
    (wf : side.OK cfg p) (mem : c ∈ side.zones k) : c ∈ (cfg.roster p).all := by
  have deck := wf.2.1.subset (List.mem_flatMap.mpr ⟨k, Zones.mem_order k, mem⟩)
  simp [Roster.all, deck]

theorem Edit.move_covered (e : Edit cfg b) (p : Seat) (src dst : Zone) (c : CardId) :
    (e.move p src dst c).Covered := by
  simp [move, Bind.bind, Pure.pure, Plan.need, Plan.bind, Plan.Covered]

theorem Edit.set_covered (e : Edit cfg b) (hb : Board.OK cfg b) (demo : cfg.edition = .demo)
    (p : Seat) (c : CardId) : (e.setSupport p c).Covered := by
  simp only [setSupport, Plan.need, Bind.bind, Plan.bind, Plan.Covered]
  intro mem
  have side := e.keep hb p
  obtain ⟨d, known⟩ := side.1.defined (side.registered mem)
  cases ability : d.support <;>
    simp [requireSupport, known, ability, demo, Plan.deny, Plan.bind, Plan.Covered, move_covered]

theorem Edit.move_possible (e : Edit cfg b) (p : Seat) (src dst : Zone) (c : CardId) :
    (∃ f, (e.move p src dst c).eval = .ok f) ↔
      src ≠ dst ∧ c ∈ (e.board p).zones src ∧
        cfg.SupportRow ((e.board p).zones.transfer src dst c .support) := by
  simp only [move, Plan.need, Bind.bind, Plan.bind, Plan.eval, Pure.pure]
  by_cases valid : src ≠ dst ∧ c ∈ (e.board p).zones src
  · by_cases row : cfg.SupportRow ((e.board p).zones.transfer src dst c .support) <;>
      simp [valid, row]
  · rw [← and_assoc]
    simp [valid]

theorem Edit.set_iff (e : Edit cfg b) (hb : Board.OK cfg b)
    (demo : cfg.edition = .demo) (p : Seat) (c : CardId) :
    (∃ f, (e.setSupport p c).eval = .ok f) ↔
      c ∈ (e.board p).zones .hand ∧ ((cfg.card c).bind CardDef.support).isSome = true ∧
        ((e.board p).zones .support).length < 5 := by
  have row := (e.keep hb p).2.2.2.2.2
  by_cases mem : c ∈ (e.board p).zones .hand
  · obtain ⟨d, known⟩ := (e.keep hb p).1.defined ((e.keep hb p).registered mem)
    cases ability : d.support <;>
      simp [setSupport, requireSupport, known, ability, demo, mem, Plan.need, Plan.deny,
        Plan.bind, Bind.bind, Plan.eval]
    rw [move_possible]
    simp [mem, Config.SupportRow, Edition.limit, demo, Zones.transfer, known, ability]
    exact ⟨fun h => by have := h.1; omega, fun h => ⟨by omega, row⟩⟩
  · simp [setSupport, Plan.need, Bind.bind, Plan.bind, Plan.eval, mem]

theorem Edit.set_effect {e f : Edit cfg b} {p : Seat} {c : CardId}
    (ok : (e.setSupport p c).eval = .ok f) :
    f.board = e.board.set p { e.board p with zones := (e.board p).zones.transfer .hand .support c } ∧
    f.events = e.events := by
  simp only [setSupport, Bind.bind, Plan.eval_bind] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  exact move_effect ok

theorem Reachable.set_covered (reach : Reachable cfg s) (phase : s.control = .phase .main)
    (p : Seat) (c : CardId) : Covered cfg s (.play p (.set c)) := by
  apply reach.main_covered phase
  · apply (Edit.set_covered _ (reachable_wf reach).1 reach.demo _ _).bind
    intro _ _; trivial
  · intro e ctrl ok
    simp only [Edit.mainAction, Bind.bind, Plan.eval_bind, Pure.pure, Plan.eval] at ok
    split at ok <;> try contradiction
    next _ success =>
      cases ok
      have ne : s.turn.actor.other ≠ s.turn.actor := by cases s.turn.actor <;> decide
      exact ⟨by simp [(Edit.set_effect success).1, Board.set, ne, Edit.begin], rfl⟩

end NarutoCard
