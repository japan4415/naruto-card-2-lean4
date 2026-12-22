import NarutoCard.Rules.Main

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board}

theorem recharge_iff (e : Edit cfg b) (t : Turn) :
    (∃ f, (e.recharge t).eval = .ok f) ↔
      (cfg.card (cfg.roster t.actor).leader).any CardDef.recovery = true ∧
        2 ≤ t.personal ∧ (e.read (cfg.roster t.actor).leader).orientation = .active := by
  cases known : cfg.card (cfg.roster t.actor).leader with
  | none => simp [recharge, known, Plan.printed, Bind.bind, Plan.bind, Plan.eval]
  | some d =>
    cases recovery : d.recovery <;>
      simp [recharge, known, recovery, Plan.printed, Plan.need, Bind.bind, Plan.bind,
        Plan.eval, Pure.pure]
    repeat' first | split | simp_all | omega

theorem recharge_effect {e f : Edit cfg b} {t : Turn} (hb : Board.OK cfg b)
    (ok : (e.recharge t).eval = .ok f) :
    (f.board t.actor).chakra.available = 5 ∧
    (∀ c ∈ (e.board t.actor).chakra.slots, (f.board t.actor).chakra.face c = some .up) ∧
    (f.read (cfg.roster t.actor).leader).orientation = .rested ∧
    (f.board t.actor).info.life = (e.board t.actor).info.life ∧
    (f.board t.actor).zones = (e.board t.actor).zones ∧
    f.board t.actor.other = e.board t.actor.other := by
  have wf := e.keep hb t.actor
  have own := wf.1.2.1 (cfg.roster t.actor).leader (by simp [Roster.all])
  have len : (e.board t.actor).chakra.slots.length = 5 := by
    rw [wf.2.2.1]; exact wf.1.2.2.2.2.1
  have other : t.actor.other ≠ t.actor := by cases t.actor <;> decide
  rw [(recharge_spec _ _ ok).2]
  simp [recover, rest, status, info, Board.set, read, own, other, Info.modify, len,
    Chakra.up_iff, Chakra.recover, Chakra.available]

end NarutoCard.Edit
