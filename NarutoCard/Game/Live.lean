import NarutoCard.Game.DrawStep
import NarutoCard.Game.Replay

namespace NarutoCard

/-- Victory is checked at these control points. During a choice, an
    effect can still return a card to an empty deck. -/
def Control.adjudicated : Control → Bool
  | .choose .. | .won _ => false
  | _ => true

def Board.live (b : Board) : Prop :=
  ∀ p, 0 < (b p).info.life ∧ (b p).zones .deck ≠ []

variable {cfg : Config} {s : GameState} {b : Board}

/-- Only the demo currently has a schedule. Revisit this lemma when
    another edition has a verified opening procedure. -/
theorem Reachable.demo (h : Reachable cfg s) : cfg.edition = .demo := by
  obtain ⟨_, _, _, ⟨_, schedule, _⟩, _⟩ := h
  cases ed : cfg.edition with
  | demo => rfl
  | retail => simp [ed, Edition.schedule] at schedule

theorem Board.live.conclude_eq (live : b.live) (cfg : Config) (c : Control) :
    (conclude cfg b c).eval = .ok c := by
  have alive (p : Seat) : defeated cfg.edition b p = false := by
    simp [defeated, exhausted, (live p).2, Nat.ne_of_gt (live p).1]
  cases c <;> simp [conclude, adjudicate, alive, exhausted, (live .first).2,
    (live .second).2, Plan.eval]

private theorem checked_live {c d : Control} (demo : cfg.edition = .demo)
    (result : (conclude cfg b c).eval = .ok d) (checked : d.adjudicated = true) :
    b.live := by
  have both : defeated .demo b .first = false ∧ defeated .demo b .second = false := by
    have done : (adjudicate .demo b c).eval = .ok d := by
      cases c <;> simp only [conclude, demo] at result <;>
        first | exact result | (cases result; contradiction)
    cases left : defeated .demo b .first <;> cases right : defeated .demo b .second <;>
      simp [adjudicate, left, right, Plan.eval] at done ⊢
    all_goals subst d; contradiction
  intro p
  have h : defeated .demo b p = false := by cases p <;> simp [both]
  simp [defeated, exhausted] at h
  exact ⟨Nat.pos_of_ne_zero h.1, h.2⟩

theorem Reachable.live (reach : Reachable cfg s) (checked : s.control.adjudicated = true) :
    s.board.live := by
  have demo := reach.demo
  obtain ⟨setup, initial, _, start, path⟩ := reach
  refine run_preserves (inv := fun u => u.control.adjudicated = true → u.board.live)
    ?_ path ?_ checked
  · intro u i t _ st h
    obtain ⟨e, c, _, board, _, result⟩ := st.action_result
    rw [board]
    exact checked_live demo result h
  · intro _ p
    obtain ⟨_, size, life⟩ := start.demo_opening demo p
    obtain ⟨_, _, ok, _⟩ := start
    refine ⟨?_, ?_⟩
    · rw [life]
      exact Nat.lt_of_lt_of_le (ok p).2.2 (Nat.le_add_right ..)
    · intro empty
      simp [PlayerState.piles, empty] at size

end NarutoCard
