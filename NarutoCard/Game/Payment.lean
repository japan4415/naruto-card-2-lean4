import NarutoCard.Game.Edit

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board}

theorem eq_of_board_events {x y : Edit cfg b} (h : x.board = y.board)
    (trace : x.eventsRev = y.eventsRev) : x = y := by
  cases x
  cases y
  cases h
  cases trace
  rfl

/-- The board payment changes only the payer's chakra. -/
theorem pay_spec {e f : Edit cfg b} {p : Seat} {n : Nat} {picks : List CardId} :
    (e.pay p n picks).eval = .ok f ↔
      (e.board p).chakra.payChakra n picks = some (f.board p).chakra ∧
      (f.board p).zones = (e.board p).zones ∧ (f.board p).info = (e.board p).info ∧
      f.eventsRev = e.eventsRev ∧ ∀ q, q ≠ p → f.board q = e.board q := by
  simp only [pay, Plan.need, Bind.bind, Plan.bind, Pure.pure, Plan.eval, Chakra.pay_spec]
  split
  · next hp =>
    constructor
    · intro h
      cases h
      simp [Board.set, hp]
      exact fun _ ne eq => False.elim (ne eq)
    · rintro ⟨⟨_, slots, spent⟩, zones, info, trace, other⟩
      apply congrArg Outcome.ok
      refine eq_of_board_events ?_ trace.symm
      funext q
      by_cases hq : q = p
      · subst q
        simp only [Board.set, ↓reduceIte]
        rw [← slots, ← spent, ← info, ← zones]
      · simp [Board.set, hq, other q hq]
  · next hp => simp [hp]

theorem pay_possible (e : Edit cfg b) (p : Seat) (n : Nat) (picks : List CardId) :
    (∃ f, (e.pay p n picks).eval = .ok f) ↔ (e.board p).chakra.CanPay n picks := by
  simp [pay, Plan.need, Bind.bind, Plan.bind, Pure.pure, Plan.eval]
  split <;> simp_all

theorem pay_effect {e f : Edit cfg b} {p : Seat} {n : Nat} {picks : List CardId}
    (hb : Board.OK cfg b) (ok : (e.pay p n picks).eval = .ok f) :
    (f.board p).chakra.available + n = (e.board p).chakra.available ∧
    (∀ c, (f.board p).chakra.face c =
      if c ∈ picks then some .down else (e.board p).chakra.face c) ∧
    (∀ q, (f.board q).zones = (e.board q).zones ∧ (f.board q).info = (e.board q).info) := by
  obtain ⟨paid, zones, info, _, other⟩ := pay_spec.mp ok
  refine ⟨Chakra.pay_count (e.keep hb p).2.2.2.1 paid, Chakra.pay_faces paid, fun q => ?_⟩
  by_cases h : q = p
  · subst q; exact ⟨zones, info⟩
  · rw [other q h]; exact ⟨rfl, rfl⟩

end NarutoCard.Edit
