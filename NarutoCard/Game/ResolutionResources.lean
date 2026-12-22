import NarutoCard.Game.PendingResources

namespace NarutoCard
variable {cfg : Config} {t : Turn} {b : Board} {q : Queue} {a : Activation}
    {e f : Edit cfg b} {p : Seat}

namespace Queue.Intact

theorem info (h : q.Intact cfg t e.board a) (p : Seat) (update : Info → Info) :
    q.Intact cfg t (e.info p update).board a := by
  apply h.reboard
  · by_cases eq : a.reply.card.owner = p <;> simp [Edit.info, Board.set, eq]
  · intro c _ slot
    by_cases eq : c.owner = p <;> simpa [Edit.info, Board.set, eq] using slot
  · intro who c _ paid
    by_cases eq : who = p <;> simpa [Edit.info, Board.set, eq] using paid

theorem refund (h : q.Intact cfg t e.board a) :
    q.Intact cfg t (e.refund a.reply.card.owner a.reply.cost).board a := by
  apply h.reboard
  · simp [Edit.refund, Board.set]
  · intro c _ slot
    by_cases eq : c.owner = a.reply.card.owner <;> simpa [Edit.refund, Board.set, eq] using slot
  · intro who c notPaid old
    by_cases eq : who = a.reply.card.owner <;>
      simpa [Edit.refund, Board.set, eq, Chakra.face, notPaid] using old

theorem move {src dst : Zone} {c : CardId} (h : q.Intact cfg t e.board a)
    (ok : (e.move p src dst c).eval = .ok f)
    (out : src ≠ .deck) (into : dst ≠ .deck) (leaving : src = .support → c = a.reply.card) :
    q.Intact cfg t f.board a := by
  rw [(Edit.move_effect ok).1]
  apply h.reboard
  · by_cases eq : a.reply.card.owner = p <;>
      simp [Board.set, eq, Zones.transfer, out.symm, into.symm]
  · intro x ne slot
    by_cases eq : x.owner = p
    · rw [eq] at slot ⊢
      simp only [Board.set, ↓reduceIte, Zones.transfer]
      split
      · subst dst; exact List.mem_cons_of_mem _ slot
      · split
        · subst src
          exact (List.mem_erase_of_ne (show x ≠ c by rw [leaving rfl]; exact ne)).mpr slot
        · exact slot
    · simpa [Board.set, eq] using slot
  · intro who x _ paid
    by_cases eq : who = p <;> simpa [Board.set, eq] using paid

theorem deploy (h : q.Intact cfg t e.board a)
    (ok : (e.enter t a.reply.card.owner .support a.reply.card).eval = .ok f) :
    q.Intact cfg t f.board a := by
  simp only [Edit.enter, Bind.bind, Plan.eval_bind_ok] at ok
  obtain ⟨_, _, _, moved, eq⟩ := ok
  cases eq
  exact (h.move moved (by decide) (by decide) (fun _ => rfl)).info _ _

theorem koAll (h : q.Intact cfg t e.board a) : q.Intact cfg t e.koAll.board a := by
  apply h.reboard
  · rw [Edit.koAll_side]; rfl
  · intro c _ slot
    rw [Edit.koAll_side]; exact slot
  · intro who c _ paid
    rw [Edit.koAll_side]; exact paid

end Queue.Intact
end NarutoCard
