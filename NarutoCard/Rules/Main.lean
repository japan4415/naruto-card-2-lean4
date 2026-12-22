module

public import NarutoCard.Game.Edit

@[expose] public section

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board}

def refresh (e : Edit cfg b) (p : Seat) : Edit cfg b :=
  e.info p fun i => { i with status := fun c => { i.status c with orientation := .active } }

theorem refresh_chakra (e : Edit cfg b) (p : Seat) :
    ((e.refresh p).board p).chakra = (e.board p).chakra := by
  simp [refresh, info, Board.set]

def clearTurn (e : Edit cfg b) (p : Seat) : Edit cfg b :=
  e.info p fun i => { i with status := fun c =>
    { i.status c with wounds := 0, bonus := 0, doubled := false, used := [] } }

def finishTurn (e : Edit cfg b) := (e.clearTurn .first).clearTurn .second

theorem finish_life (e : Edit cfg b) (p : Seat) :
    (e.finishTurn.board p).info.life = (e.board p).info.life := by
  cases p <;> rfl

theorem finish_wounds (e : Edit cfg b) (c : CardId) :
    (e.finishTurn.read c).wounds = 0 := by
  cases c with | mk p n => cases p <;> rfl

def rest (e : Edit cfg b) (c : CardId) :=
  e.status c fun u => { u with orientation := .rested }

def enter (e : Edit cfg b) (t : Turn) (p : Seat) (src : Zone) (c : CardId)
    (muted := false) : Plan (Edit cfg b) := do
  let _ ← Plan.need (c.owner = p) "not controlled"
  let next ← e.move p src .field c
  return next.status c fun u =>
    { entered := t.number, incarnation := u.incarnation + 1, muted := muted }

def summon (e : Edit cfg b) (t : Turn) (c : CardId) : Plan (Edit cfg b) := do
  let slot := (cfg.roster t.actor).summon
  let _ ← Plan.need (cfg.isKind c .character = true) "normal deployment requires character"
  let _ ← Plan.need ((e.read slot).orientation = .active) "summon rested"
  (e.rest slot).enter t t.actor .hand c

theorem summon_requires_active (e : Edit cfg b) (t : Turn) (c : CardId) {f : Edit cfg b}
    (h : (e.summon t c).eval = .ok f) :
    cfg.isKind c .character = true ∧
    (e.read (cfg.roster t.actor).summon).orientation = .active := by
  simp only [summon, Plan.need, Bind.bind, Plan.bind, Plan.eval] at h
  split at h
  · split at h <;> first | contradiction | exact ⟨by assumption, by assumption⟩
  · contradiction

def recharge (e : Edit cfg b) (t : Turn) : Plan (Edit cfg b) := do
  let leader := (cfg.roster t.actor).leader
  let d ← Plan.printed (cfg.card leader) "leader"
  if !d.recovery then return ← .missing "leader recovery"
  let _ ← Plan.need (2 ≤ t.personal) "first personal turn"
  let _ ← Plan.need ((e.read leader).orientation = .active) "leader rested"
  return (e.rest leader).recover t.actor

theorem recharge_spec (e : Edit cfg b) (t : Turn) {f : Edit cfg b}
    (h : (e.recharge t).eval = .ok f) :
    2 ≤ t.personal ∧ f = (e.rest (cfg.roster t.actor).leader).recover t.actor := by
  simp only [recharge, Plan.printed, Bind.bind, Pure.pure] at h
  split at h
  · simp only [Plan.bind] at h
    split at h
    · contradiction
    · simp only [Plan.need, Plan.bind, Plan.eval] at h
      split at h
      · next time =>
        split at h
        · exact ⟨time, (Outcome.ok.inj h).symm⟩
        · contradiction
      · contradiction
  · contradiction

end NarutoCard.Edit
