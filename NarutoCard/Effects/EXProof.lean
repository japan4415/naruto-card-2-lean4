import NarutoCard.Effects.EX

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board}

/-- If these two individuals meet the printed threshold, both moves
    succeed in one edit. No power data is needed for a zero threshold. -/
theorem sacrifice_pair (e : Edit cfg b) (p : Seat) (a c : CardId) (n : Nat)
    (hb : Board.OK cfg b) (distinct : a ≠ c)
    (left : a ∈ (e.board p).zones .field) (right : c ∈ (e.board p).zones .field)
    (power : 0 < n → ∃ x y, (e.offense a).eval = .ok x ∧ (e.offense c).eval = .ok y ∧
      n ≤ x.power ∧ n ≤ y.power) :
    ∃ f, (e.sacrifice p a c n).eval = .ok f ∧
      (f.board p).zones .field = (((e.board p).zones .field).erase a).erase c ∧
      (f.board p).zones .trash = c :: a :: (e.board p).zones .trash ∧
      f.board p.other = e.board p.other ∧
      f.events = e.events ++ [.exCost [a, c]] := by
  have moveOne (g : Edit cfg b) (j : CardId) (mem : j ∈ (g.board p).zones .field) :
      ∃ f, (g.move p .field .trash j).eval = .ok f := by
    have capacity := (g.keep hb p).2.2.2.2
    simp [move, Plan.need, Bind.bind, Plan.bind, Plan.eval, Pure.pure,
      mem, Zones.transfer, capacity]
  obtain ⟨g, first⟩ := moveOne e a left
  obtain ⟨changed, kept⟩ := move_effect first
  have still : c ∈ (g.board p).zones .field := by
    simpa [changed, Board.set, Zones.transfer, List.mem_erase_of_ne distinct.symm] using right
  obtain ⟨h, second⟩ := moveOne g c still
  obtain ⟨changed', kept'⟩ := move_effect second
  refine ⟨h.note (.exCost [a, c]), ?_, ?_⟩
  · by_cases pos : 0 < n
    · obtain ⟨x, y, hx, hy, px, py⟩ := power pos
      simp [sacrifice, distinct, left, right, pos, Plan.need, Pure.pure, Bind.bind,
        Plan.eval_bind, Plan.eval, hx, hy, px, py, first, second]
    · simp [sacrifice, distinct, left, right, pos, Plan.need, Pure.pure, Bind.bind,
        Plan.eval_bind, Plan.eval, first, second]
  · have other : p.other ≠ p := by cases p <;> decide
    rw [note_events, kept', kept]
    simp [note, changed', changed, Board.set, Zones.transfer, other]

end NarutoCard.Edit
