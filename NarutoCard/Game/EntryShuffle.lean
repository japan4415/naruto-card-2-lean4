import NarutoCard.Game.SetCoverage

namespace NarutoCard

theorem Plan.eval_bind_ok {α β : Type} {p : Plan α} {f : α → Plan β} {y : β} :
    (p.bind f).eval = .ok y ↔ ∃ x, p.eval = .ok x ∧ (f x).eval = .ok y := by
  rw [eval_bind]
  cases p.eval <;> simp

namespace Edit
variable {cfg : Config} {b : Board} {e f : Edit cfg b} {p : Seat}
  {t : Turn} {c : CardId} {src dst : Zone} {xs : List CardId}

theorem move_other (ok : (e.move p src dst c).eval = .ok f) :
    f.board p.other = e.board p.other := by
  rw [(move_effect ok).1]
  cases p <;> rfl

theorem enter_iff (hb : Board.OK cfg b) (e : Edit cfg b) (t : Turn) (p : Seat)
    (src : Zone) (c : CardId) (muted : Bool) :
    (∃ f, (e.enter t p src c muted).eval = .ok f) ↔
      src ≠ .field ∧ c ∈ (e.board p).zones src := by
  simp only [enter, Plan.need, Bind.bind, Plan.bind, Plan.eval, Pure.pure]
  constructor
  · rintro ⟨f, ok⟩
    split at ok <;> try contradiction
    obtain ⟨g, moved, _⟩ := Plan.eval_bind_ok.mp ok
    obtain ⟨ne, mem, _⟩ := (move_possible ..).mp ⟨_, moved⟩
    exact ⟨ne, mem⟩
  · rintro ⟨ne, mem⟩
    rw [dite_eq_left ((e.keep hb p).mobile mem).1]
    obtain ⟨g, ok⟩ := Plan.decides (move_covered e p src .field c) |>.resolve_right (by
      rintro ⟨_, bad⟩
      exact (e.move_premises hb _ ne mem (by decide)).no_reject (Plan.eval_illegal.mp bad))
    exact ⟨_, Plan.eval_bind_ok.mpr ⟨g, ok, rfl⟩⟩

theorem enter_effect {muted : Bool} (ok : (e.enter t p src c muted).eval = .ok f) :
    c.owner = p ∧ f.board p.other = e.board p.other ∧
    (f.board p).zones = (e.board p).zones.transfer src .field c ∧
    (f.board p).info.life = (e.board p).info.life ∧
    f.read c = { entered := t.number, incarnation := (e.read c).incarnation + 1, muted } := by
  simp only [enter, Plan.need, Bind.bind, Plan.bind, Plan.eval, Pure.pure] at ok
  split at ok <;> try contradiction
  next owner =>
    obtain ⟨g, moved, result⟩ := Plan.eval_bind_ok.mp ok
    cases result
    have other : p.other ≠ p := by cases p <;> decide
    simp [read, status, info, Board.set, owner, other, (move_effect moved).1, Info.modify]

theorem shuffle_iff (e : Edit cfg b) (p : Seat) (xs : List CardId) :
    (∃ f, (e.shuffle p xs).eval = .ok f) ↔ xs.Perm ((e.board p).zones .deck) := by
  simp only [shuffle, Plan.need, Bind.bind, Plan.bind, Plan.eval, Pure.pure]
  split <;> simp_all

theorem shuffle_effect (ok : (e.shuffle p xs).eval = .ok f) :
    f.board = e.board.set p { e.board p with zones := (e.board p).zones.put .deck xs } ∧
    f.events = e.events := by
  simp only [shuffle, Plan.need, Bind.bind, Plan.bind, Plan.eval, Pure.pure] at ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨rfl, rfl⟩

theorem shuffle_other (ok : (e.shuffle p xs).eval = .ok f) :
    f.board p.other = e.board p.other := by
  rw [(shuffle_effect ok).1]
  cases p <;> rfl

end Edit
end NarutoCard
