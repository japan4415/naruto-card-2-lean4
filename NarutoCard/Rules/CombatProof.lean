import NarutoCard.Rules.Declaration

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board}

theorem leader_damage (e : Edit cfg b) (src dst : CardId) (a : Offense)
    (leader : dst = (cfg.roster dst.owner).leader)
    (printed : (cfg.card src).bind CardDef.offense = some a) :
    (e.applyDamage src dst).eval =
      .ok (e.info dst.owner fun i => { i with life := i.life - a.dmg }) := by
  rw [applyDamage, ite_eq_left leader]
  simp [Plan.printed, printed, Bind.bind, Plan.bind, damage, Pure.pure, Plan.eval]

theorem character_damage (e : Edit cfg b) (src dst : CardId) (a : Offense)
    (character : dst ≠ (cfg.roster dst.owner).leader)
    (stats : (e.offense src).eval = .ok a) :
    (e.applyDamage src dst).eval = (e.hit dst a.power).eval := by
  simp [applyDamage, character, Bind.bind, Plan.eval_bind, stats, damage]

theorem hit_knocks_out (e : Edit cfg b) (c : CardId) (d hp : Nat)
    (hb : Board.OK cfg b) (mem : c ∈ (e.board c.owner).zones .field)
    (known : (cfg.card c).bind CardDef.hp = some hp) (ko : hp ≤ (e.read c).wounds + d) :
    ∃ f, (e.hit c d).eval = .ok f ∧
      (f.board c.owner).zones = (e.board c.owner).zones.transfer .field .trash c ∧
      f.events = e.events ++ [.ko [c]] := by
  rw [hit_lethal e c d hp known ko]
  let g := e.status c (fun u => { u with wounds := (e.read c).wounds + d })
  have here : c ∈ (g.board c.owner).zones .field := by
    simpa [g, status, info, Board.set] using mem
  have capacity := (g.keep hb c.owner).2.2.2.2
  have success : ∃ f, (g.knockOut c).eval = .ok f := by
    simp [knockOut, move, Plan.need, Bind.bind, Plan.bind, Plan.eval, Pure.pure,
      note, here, Zones.transfer, capacity]
  obtain ⟨f, ok⟩ := success
  obtain ⟨zones, event⟩ := knockOut_effect ok
  exact ⟨f, ok, by simpa [g, status, info, Board.set] using zones, event⟩

theorem hit_other {e f : Edit cfg b} {c : CardId} {d : Nat} {p : Seat}
    (other : p ≠ c.owner) (ok : (e.hit c d).eval = .ok f) :
    f.board p = e.board p := by
  simp only [hit, Plan.printed, Bind.bind, Pure.pure] at ok
  split at ok
  · simp only [Plan.bind] at ok
    split at ok
    · unfold knockOut at ok
      rw [(move_effect ok).1]
      simp [note, status, info, Board.set, other]
    · cases ok
      simp [status, info, Board.set, other]
  · contradiction

theorem no_counter {e f : Edit cfg b} {src dst : CardId}
    (other : src.owner ≠ dst.owner) (ok : (e.applyDamage src dst).eval = .ok f) :
    f.board src.owner = e.board src.owner := by
  unfold applyDamage at ok
  split at ok
  · simp only [Plan.printed, Bind.bind, Pure.pure] at ok
    split at ok <;> try contradiction
    cases ok
    simp [info, Board.set, other]
  · simp only [Bind.bind, Plan.eval_bind] at ok
    split at ok <;> try contradiction
    exact hit_other other ok

theorem resolve_no_counter {e f : Edit cfg b} {a : Attack}
    (other : a.source.id.owner ≠ a.target.id.owner) (ok : (e.resolve a).eval = .ok f) :
    f.board a.source.id.owner = e.board a.source.id.owner := by
  simp only [resolve, Bind.bind, Pure.pure] at ok
  split at ok
  · cases ok; rfl
  split at ok <;> try contradiction
  split at ok
  · rw [Plan.eval_bind] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    exact no_counter other ok
  · exact no_counter other ok

/-- Intervening responses may change the board. Only compare the board
    immediately before damage resolution with its result. -/
theorem declared_no_counter {e f : Edit cfg b} {t : Turn} {src dst : CardId} {a : Attack}
    {start : Board} {before after : Edit cfg start} (hb : Board.OK cfg b)
    (declared : (e.declare t src dst).eval = .ok (f, a))
    (ok : (before.resolve a).eval = .ok after) :
    after.board t.actor = before.board t.actor := by
  obtain ⟨own, opp, _⟩ := declared_sides hb declared
  have ne : a.source.id.owner ≠ a.target.id.owner := by
    rw [own, opp]
    cases t.actor <;> decide
  rw [← own]
  exact resolve_no_counter ne ok

end NarutoCard.Edit
