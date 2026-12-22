import NarutoCard.Game.Resume

namespace NarutoCard
variable {cfg : Config} {s : GameState} {p : Seat} {q : Queue}

theorem Edit.inspect_result {b : Board} (e : Edit cfg b) (t : Turn) (q : Queue)
    {c : CardId} {xs : List CardId} (deck : (e.board p).zones .deck = c :: xs)
    (bottom : Bool) :
    ∃ f, (e.answer t p (.inspect q) (.place bottom)).eval = .ok f ∧
      (f.board p).zones .deck = (if bottom then xs ++ [c] else c :: xs) ∧
      (∀ a : Activation, a.committed f.board = a.committed e.board) ∧
      ∀ who, defeated .demo f.board who = defeated .demo e.board who := by
  cases bottom with
  | false => exact ⟨e, by simp [answer, deck, Pure.pure, Plan.eval], deck, fun _ => rfl, fun _ => rfl⟩
  | true =>
    have perm : (xs ++ [c]).Perm ((e.board p).zones .deck) := by
      rw [deck]; exact bottom_perm _ _
    simp only [answer, deck, ↓reduceIte]
    simp only [shuffle, Plan.need, Bind.bind,
      Plan.bind, Pure.pure, Plan.eval]
    split
    · simp only [Outcome.ok.injEq, exists_eq_left']
      refine ⟨by simp [Board.set], ?_, ?_⟩
      · intro a
        by_cases h : a.reply.card.owner = p <;> simp [Activation.committed, Board.set, h, Zones.put]
      · intro who
        by_cases h : who = p <;> simp [defeated, exhausted, Board.set, h, deck]
    · contradiction

theorem Reachable.inspect_covered_iff (reach : Reachable cfg s)
    (phase : s.control = .choose p (.inspect q)) (bottom : Bool) :
    Covered cfg s (.play p (.answer (.place bottom))) ↔
      ∃ who, defeated .demo s.board who = false := by
  obtain ⟨nonempty, ready⟩ := (reachable_wf reach).inspection phase
  obtain ⟨c, xs, deck⟩ := List.exists_cons_of_ne_nil nonempty
  obtain ⟨f, ok, _, keep, life⟩ := (Edit.begin cfg s.board).inspect_result s.turn q
    (p := p) deck bottom
  have action : (s.actions cfg (.play p (.answer (.place bottom)))).eval = .ok (f, q.next) := by
    simp [GameState.actions, phase, Edit.play, Control.player, Plan.need, Bind.bind,
      Plan.bind, Plan.eval_bind, ok, Plan.eval, Pure.pure]
  have valid : q.next.valid cfg s.afterTurn f.board = true := by
    rw [show s.afterTurn = s.turn by simp [GameState.afterTurn, phase]]
    exact (ready.reboard fun a _ h => (keep a).trans h).next
  rw [covered_resume_iff reach.demo action q.next_checked valid]
  simp only [life, Edit.begin]

end NarutoCard
