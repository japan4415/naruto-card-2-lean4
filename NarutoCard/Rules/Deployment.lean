import NarutoCard.Rules.Main

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board}

/-- The hand-to-field move has no support-area side condition on a
    well-formed board. Normal deployment needs no chakra payment. -/
theorem summon_iff (hb : Board.OK cfg b) (e : Edit cfg b) (t : Turn) (c : CardId) :
    (∃ f, (e.summon t c).eval = .ok f) ↔
    cfg.isKind c .character = true ∧ (e.read (cfg.roster t.actor).summon).orientation = .active ∧
      c ∈ (e.board t.actor).zones .hand := by
  have row := (e.keep hb t.actor).2.2.2.2
  have slot := (e.keep hb t.actor).1.2.1 (cfg.roster t.actor).summon (by simp [Roster.all])
  have own (mem : c ∈ (e.board t.actor).zones .hand) := ((e.keep hb t.actor).mobile mem).1
  simp [summon, enter, move, Plan.need, Bind.bind, Plan.bind, Plan.eval, Pure.pure, rest,
    status, info, Board.set, slot, Zones.transfer, row]
  by_cases mem : c ∈ (e.board t.actor).zones .hand
  · simp [mem, own mem]
    repeat' first | split | simp_all
  · simp [mem]
    repeat' first | split | simp_all

theorem summon_effect {e f : Edit cfg b} {t : Turn} {c : CardId}
    (hb : Board.OK cfg b) (ok : (e.summon t c).eval = .ok f) :
    (f.board t.actor).zones = (e.board t.actor).zones.transfer .hand .field c ∧
    (f.board t.actor).chakra = (e.board t.actor).chakra ∧
    f.board t.actor.other = e.board t.actor.other ∧
    (f.read (cfg.roster t.actor).summon).orientation = .rested ∧
    f.read c = { entered := t.number, incarnation := (e.read c).incarnation + 1 } := by
  obtain ⟨kind, active, mem⟩ := (summon_iff hb e t c).mp ⟨f, ok⟩
  have legal := (e.keep hb t.actor).1
  have slot := legal.2.1 (cfg.roster t.actor).summon (by simp [Roster.all])
  have own := ((e.keep hb t.actor).mobile mem).1
  have ne : c ≠ (cfg.roster t.actor).summon := by
    rintro rfl
    have k := legal.2.2.2.1
    simp only [Config.isKind, beq_iff_eq] at k kind
    rw [k] at kind
    contradiction
  have row := (e.keep hb t.actor).2.2.2.2
  have other : t.actor.other ≠ t.actor := by cases t.actor <;> decide
  simp [summon, enter, move, Plan.need, Bind.bind, Plan.bind, Plan.eval, Pure.pure, rest,
    status, info, Board.set, slot, Zones.transfer, row, kind, active, mem, own] at ok
  subst f
  simp [read, Board.set, other, own, slot, Info.modify, ne, Ne.symm ne]

end NarutoCard.Edit
