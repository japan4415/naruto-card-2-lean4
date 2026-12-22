module

public import NarutoCard.Rules.Attack

@[expose] public section

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board}

def addPower (e : Edit cfg b) (c : CardId) (n : Nat) :=
  e.status c fun u => { u with bonus := u.bonus + n }

theorem boost_only (e : Edit cfg b) (c : CardId) (n : Nat) :
    (e.addPower c n).read c = { e.read c with bonus := (e.read c).bonus + n } ∧
    ∀ j, j ≠ c → (e.addPower c n).read j = e.read j :=
  ⟨e.read_status c _, fun _ h => e.read_other h _⟩

theorem boost_expires (e : Edit cfg b) (c : CardId) (n : Nat) :
    ((e.addPower c n).finishTurn.read c).bonus = 0 := by
  cases c with | mk p k => cases p <;> rfl

theorem boost_stats (e : Edit cfg b) (c : CardId) (n : Nat) (a : Offense)
    (h : (cfg.card c).bind CardDef.offense = some a) (one : (e.read c).doubled = false) :
    ((e.addPower c n).offense c).eval =
      .ok ⟨a.dmg, a.power + (e.read c).bonus + n⟩ := by
  simp [offense, h, Plan.printed, Bind.bind, Plan.bind, Pure.pure, Plan.eval,
    (e.boost_only c n).1, one, Offense.boost, Nat.add_assoc]

theorem double_stats (e : Edit cfg b) (c : CardId) (a : Offense)
    (h : (cfg.card c).bind CardDef.offense = some a)
    (d : (e.read c).doubled = true) (z : (e.read c).bonus = 0) :
    (e.offense c).eval = .ok ⟨a.dmg, a.power * 2⟩ := by
  simp [offense, h, d, z, Plan.printed, Bind.bind, Plan.bind, Pure.pure, Plan.eval]

def activate (e : Edit cfg b) (t : Turn) (id : EffectId) (cost : List CardId) :
    Plan (Edit cfg b × MainEffect) := do
  let c := (cfg.roster t.actor).leader
  let a ← Plan.printed ((cfg.card c).bind CardDef.main) "leader main"
  let _ ← Plan.need (id = a.id) "unknown ability on leader"
  if id ∈ (e.read c).used then
    match a.frequency with
    | .once => return ← Plan.deny "already used"
    | .unmarked =>
      let again ← Plan.known cfg.rulings.repeatUnmarked "unmarked repeat"
      let _ ← Plan.need (again = true) "already used"
    | .repeatable => pure ()
  let paid ← e.pay t.actor a.cost cost
  return (paid.status c (fun u => { u with used := id :: u.used }), a.effect)

def strengthen (e : Edit cfg b) (t : Turn) (target : CardId) (n : Nat) :
    Plan (Edit cfg b) := do
  let _ ← Plan.need (target ∈ (e.board target.owner).zones .field) "character required"
  if target.owner != t.actor then return ← .question "boost opposing character"
  return e.addPower target n

end NarutoCard.Edit
