import NarutoCard.Game.ActionProof
import NarutoCard.Rules.Init

namespace NarutoCard
variable {cfg : Config} {s t : GameState}

def PlayerState.piles (side : PlayerState) : Piles CardId :=
  ⟨side.zones .deck, side.zones .hand⟩

theorem Init.demo_opening {i : Setup} (start : Init cfg i s) (demo : cfg.edition = .demo)
    (p : Seat) :
    (s.board p).piles.hand.length = 5 ∧ (s.board p).piles.deck.length = 25 ∧
    (s.board p).info.life = (cfg.printedLife p).getD 0 + (if p = i.starter then 0 else 2) := by
  obtain ⟨r, schedule, ok, _, _, board⟩ := start
  rw [demo, Edition.schedule] at schedule
  cases schedule
  have sizes := (ok p).2.1.sizes
  rw [(ok p).1.2.2.2.2.2.2.1, demo] at sizes
  rw [board]
  exact ⟨sizes.1, sizes.2, rfl⟩

theorem Edit.draw_possible {b : Board} (e : Edit cfg b) (p : Seat) (n : Nat) :
    (∃ f, (e.draw p n).eval = .ok f) ↔ n ≤ ((e.board p).zones .deck).length := by
  simp only [draw]
  split <;> simp_all [Plan.eval]

theorem Edit.draw_effect {b : Board} {e f : Edit cfg b} {p : Seat} {n : Nat}
    (ok : (e.draw p n).eval = .ok f) :
    Run Draw (e.board p).piles (List.replicate n ()) (f.board p).piles ∧
    f.board = e.board.set p { e.board p with zones := dealMore (e.board p).zones n } := by
  simp only [draw] at ok
  split at ok <;> try contradiction
  next enough =>
    cases ok
    refine ⟨?_, rfl⟩
    simpa [PlayerState.piles, Board.set] using dealMore_run (e.board p).zones n enough

theorem Step.draw_schedule (st : Step cfg s .auto t) (phase : s.control = .phase .draw) :
    ∃ r, cfg.edition.schedule = some r ∧
      Run Draw (s.board s.turn.actor).piles (List.replicate (r.drawCount s.turn) ())
        (t.board s.turn.actor).piles ∧
      t.board = s.board.set s.turn.actor { s.board s.turn.actor with
        zones := Edit.dealMore (s.board s.turn.actor).zones (r.drawCount s.turn) } := by
  obtain ⟨e, c, result, board, _⟩ := st.action_result
  simp only [GameState.actions, phase, Edit.automatic, Bind.bind, Plan.known, Pure.pure] at result
  split at result <;> try contradiction
  next r known =>
    simp only [Plan.bind, Plan.eval_bind, Plan.eval] at result
    split at result <;> try contradiction
    next f draw =>
      cases result
      rw [board]
      exact ⟨r, known, Edit.draw_effect draw⟩

theorem Step.demo_draw (st : Step cfg s .auto t) (phase : s.control = .phase .draw)
    (demo : cfg.edition = .demo) :
    Run Draw (s.board s.turn.actor).piles
      (List.replicate (if s.turn.number = 1 then 1 else 2) ()) (t.board s.turn.actor).piles := by
  obtain ⟨r, schedule, run, _⟩ := st.draw_schedule phase
  rw [demo, Edition.schedule] at schedule
  cases schedule
  exact run

end NarutoCard
