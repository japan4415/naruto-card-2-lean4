import NarutoCard.Cards.Power
import NarutoCard.Effects.Leader
import NarutoCard.Game.Payment

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board}

theorem once_spent (e : Edit cfg b) (t : Turn) (a : Ability) (cost : List CardId)
    (text : (cfg.card (cfg.roster t.actor).leader).bind CardDef.main = some a)
    (limit : a.frequency = .once) (used : a.id ∈ (e.read (cfg.roster t.actor).leader).used) :
    (e.activate t a.id cost).eval = .illegal "already used" := by
  simp [activate, text, limit, used, Plan.need, Plan.printed, Plan.deny, Bind.bind,
    Plan.bind, Plan.eval]

/-- This clause uses the printed ability, independently of number and color. -/
theorem once_boost (e : Edit cfg b) (t : Turn) (c k : CardId) (hb : Board.OK cfg b)
    (text : (cfg.card (cfg.roster t.actor).leader).bind CardDef.main = Cards.st01001.main)
    (fresh : 0 ∉ (e.read (cfg.roster t.actor).leader).used)
    (up : (e.board t.actor).chakra.face k = some .up)
    (onField : c ∈ (e.board t.actor).zones .field) :
    ∃ f, (e.useMain t 0 [k] (some c)).eval = .ok (f, .phase .main) ∧
      (f.board t.actor).chakra.available + 1 = (e.board t.actor).chakra.available ∧
      (f.board t.actor).chakra.face k = some .down ∧
      (f.read c).bonus = (e.read c).bonus + 3 ∧
      (f.finishTurn.read c).bonus = 0 ∧
      (∀ a, (cfg.card c).bind CardDef.offense = some a → (e.read c).doubled = false →
        (f.offense c).eval = .ok ⟨a.dmg, a.power + (e.read c).bonus + 3⟩) ∧
      (∀ picks, (f.activate t 0 picks).eval = .illegal "already used") := by
  let l := (cfg.roster t.actor).leader
  have own := ((e.keep hb t.actor).mobile onField).1
  have owner := (e.keep hb t.actor).1.2.1 l (by simp [l, Roster.all])
  have canPay : (e.board t.actor).chakra.CanPay 1 [k] := by simp [Chakra.CanPay, up]
  obtain ⟨paid, ok⟩ := (pay_possible e t.actor 1 [k]).mpr canPay
  obtain ⟨count, faces, unchanged⟩ := pay_effect hb ok
  let used := paid.status l (fun u => { u with used := 0 :: u.used })
  let f := used.addPower c 3
  have defn : (cfg.card l).bind CardDef.main =
      some ⟨0, 1, .once, .boost 3⟩ := text
  have act : (e.activate t 0 [k]).eval = .ok (used, .boost 3) := by
    simp [activate, text, Cards.st01001, Cards.starterLeader, Cards.demoLeader, Plan.printed,
      Plan.need, Bind.bind, Plan.eval_bind, Plan.eval, fresh, ok, Pure.pure, used, l]
  have same : (used.read c).bonus = (e.read c).bonus ∧
      (used.read c).doubled = (e.read c).doubled := by
    simp [used, status, read, info, Board.set, own, owner, Info.modify, (unchanged _).2]
    split <;> simp_all
  refine ⟨f, ?_, ?_, ?_, ?_, used.boost_expires c 3, ?_, ?_⟩
  · have loc : c ∈ (used.board t.actor).zones .field := by
      simpa [used, status, info, Board.set, owner, (unchanged _).1] using onField
    simp [useMain, Bind.bind, Plan.eval_bind, act, strengthen, loc, Plan.need, Plan.eval,
      own, Pure.pure, f]
  · simpa [f, addPower, used, status, info, Board.set, own, owner] using count
  · simpa [f, addPower, used, status, info, Board.set, own, owner] using faces k
  · simp [f, (used.boost_only c 3).1, same.1]
  · intro a printed normal
    rw [← same.1]
    exact used.boost_stats c 3 a printed (same.2.trans normal)
  · intro picks
    have mark : 0 ∈ (f.read l).used := by
      simp [f, addPower, used, status, read, info, Board.set, own, owner, Info.modify]
      split <;> simp_all
    exact once_spent f t _ picks defn rfl mark

end NarutoCard.Edit
