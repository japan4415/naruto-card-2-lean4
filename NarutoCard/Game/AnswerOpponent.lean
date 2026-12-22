import NarutoCard.Game.EntryShuffle

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board} {e f : Edit cfg b}
    {p : Seat} {r : Request} {t : Turn} {a : Answer}

theorem status_defeat (e : Edit cfg b) (c : CardId) (change : Status → Status) (who : Seat) :
    defeated .demo (e.status c change).board who = defeated .demo e.board who := by
  by_cases h : who = c.owner <;>
    simp [defeated, exhausted, status, info, Board.set, Info.modify, h]

theorem reveal_other {c : CardId} (ok : (e.revealTop p).eval = .ok (f, c)) :
    f.board p.other = e.board p.other := by
  unfold revealTop at ok
  split at ok <;> try contradiction
  cases ok
  cases p <;> rfl

/-- A block can target the opponent. It changes a status, never that
    player's life or deck. Search and hand selection move only own cards. -/
theorem answer_other (ok : (e.answer t p r a).eval = .ok f) :
    defeated .demo f.board p.other = defeated .demo e.board p.other := by
  cases r <;> cases a <;> simp only [answer, Bind.bind, Plan.eval_bind_ok, Pure.pure,
    Plan.eval, Outcome.ok.injEq, Plan.deny, Plan.need, ↓reduceDIte, reduceCtorEq,
    exists_eq_left'] at ok
  case hand.card =>
    rw [defeated, exhausted, move_other (show (e.move p .hand _ _).eval = .ok f from ok)]
    rfl
  case inspect.place =>
    split at ok <;> try contradiction
    split at ok
    · rw [defeated, exhausted, shuffle_other ok]; rfl
    · cases ok; rfl
  case block.card =>
    obtain ⟨_, _, rfl⟩ := ok
    exact status_defeat ..
  case conditionalBlock.card =>
    obtain ⟨_, _, ⟨g, top⟩, reveal, d, _, result⟩ := ok
    have same : defeated .demo g.board p.other = defeated .demo e.board p.other := by
      rw [defeated, exhausted, reveal_other reveal]; rfl
    split at result <;> cases result
    · exact (status_defeat ..).trans same
    · exact same
  case twin.search | named.search =>
    obtain ⟨_, _, _, _, _, _, g, entered, last⟩ := ok
    have same := (enter_effect entered).2.1
    suffices f.board p.other = e.board p.other by rw [defeated, exhausted, this]; rfl
    unfold afterSearch at last
    split at last <;> obtain ⟨_, _, result⟩ := Plan.eval_bind_ok.mp last
    all_goals
      dsimp only at result
      split at result
      · exact (shuffle_other result).trans same
      · cases result; exact same
      · contradiction
  all_goals cases ok; rfl

end NarutoCard.Edit
