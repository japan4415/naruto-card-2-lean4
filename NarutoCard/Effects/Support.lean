module

public import NarutoCard.Model.Window
public import NarutoCard.Rules.Attack

@[expose] public section

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board}

/-- A catalog entry specifies which supports exist in the modeled revision.
    Unknown numbers and revision mismatches provide no such evidence. -/
def requireSupport (d : Option CardDef) : Plan Support :=
  match d.bind CardDef.support with
  | some s => .give s
  | none => if d.isSome then Plan.deny "no support ability" else .missing "card definition"

def setSupport (e : Edit cfg b) (p : Seat) (c : CardId) : Plan (Edit cfg b) := do
  let _ ← Plan.need (c ∈ (e.board p).zones .hand) "not in hand"
  let _ ← requireSupport (cfg.card c)
  if cfg.edition != .demo then return ← .question "support capacity"
  e.move p .hand .support c

def rested (e : Edit cfg b) (c : CardId) : Bool :=
  ((e.board c.owner).zones .field).contains c && (e.read c).orientation == .rested

def checkTargets (e : Edit cfg b) (w : Window) (a : Reply) : Targets → Plan Unit
  | .none => do
    let _ ← Plan.need (a.targets = [] ∧ a.against = none) "unexpected targets"
  | .rested maxCount => do
    let _ ← Plan.need (a.against = none ∧ a.targets.Nodup ∧ a.targets.length ≤ maxCount ∧
      ∀ c ∈ a.targets, e.rested c = true) "rested character targets"
  | .character allowEX => do
    let [c] := a.targets | Plan.deny "one character required"
    let _ ← Plan.need (a.against = none ∧ c ∈ (e.board c.owner).zones .field ∧
      (allowEX = true ∨ cfg.isKind c .character = true)) "character type"
  | .opponentSupport => do
    let some serial := a.against | Plan.deny "activation required"
    let _ ← Plan.need (a.targets = [] ∧ w.pending.head?.any (fun x =>
      x.serial == serial && x.reply.card.owner != w.priority && !x.negated) = true)
      "opposing activation"

def sources (e : Edit cfg b) (t : Turn) (p : Seat) :=
  (e.board p).zones .support ++ (if p = t.actor then (e.board p).zones .hand else [])

def timing (t : Turn) (w : Window) (s : Support) : Bool :=
  match s.timing with
  | .defending => w.attack.isSome && w.priority != t.actor
  | .ownMain => w.attack.isNone && w.priority == t.actor
  | .quick => true
  | .response => !w.pending.isEmpty

/-- A necessary condition only. Target selection and the exact payment
    are still checked before an activation is accepted. -/
def offer (e : Edit cfg b) (t : Turn) (w : Window) (s : Support) : Bool :=
  timing t w s && s.cost ≤ (e.board w.priority).chakra.available

theorem offer_of_payable {e : Edit cfg b} {t : Turn} {w : Window} {s : Support}
    {picks : List CardId} (hb : Board.OK cfg b) (time : timing t w s = true)
    (pay : (e.board w.priority).chakra.CanPay s.cost picks) :
    e.offer t w s = true := by
  let pool := (e.board w.priority).chakra
  have paid : pool.payChakra s.cost picks = some { pool with spent := picks ++ pool.spent } :=
    Chakra.pay_spec.mpr ⟨pay, rfl, rfl⟩
  have enough := Chakra.pay_count (e.keep hb w.priority).2.2.2.1 paid
  have bound : s.cost ≤ (e.board w.priority).chakra.available :=
    enough ▸ Nat.le_add_left _ _
  simp [offer, time, bound]

def targetExists (e : Edit cfg b) : Targets → Bool
  | .character allowEX =>
    ((e.board .first).zones .field ++ (e.board .second).zones .field).any
      (fun c => allowEX || cfg.isKind c .character)
  | _ => true

theorem checkTargets_exists {e : Edit cfg b} {w : Window} {a : Reply} {targets : Targets}
    (ok : (e.checkTargets w a targets).eval = .ok ()) :
    e.targetExists targets = true := by
  cases targets <;> try rfl
  simp only [checkTargets, Plan.need, Bind.bind, Plan.bind] at ok
  split at ok
  · next c _ =>
    rw [Plan.eval] at ok
    split at ok
    · next valid =>
      apply List.any_eq_true.mpr
      refine ⟨c, List.mem_append.mpr ?_, ?_⟩
      have mem := valid.2.1
      · cases own : c.owner <;> rw [own] at mem <;> simp [mem]
      · simpa only [Bool.or_eq_true] using valid.2.2
    · contradiction
  · contradiction

def candidate (e : Edit cfg b) (t : Turn) (w : Window) : Bool :=
  (e.sources t w.priority).any fun c => ((cfg.card c).bind CardDef.support).any fun s =>
    e.offer t w s && e.targetExists s.targets

def respond (e : Edit cfg b) (t : Turn) (w : Window) (a : Reply) :
    Plan (Edit cfg b × Window) := do
  let p := w.priority
  let c := a.card
  let _ ← Plan.need (c.owner = p ∧ w.pending.all (fun x => x.reply.card != c) = true)
    "unavailable support"
  let _ ← Plan.need (c ∈ e.sources t p) "support source"
  let s ← requireSupport (cfg.card c)
  let _ ← Plan.need (e.offer t w s = true) "support timing or cost"
  e.checkTargets w a s.targets
  let f ← if c ∈ (e.board p).zones .support then pure e else do
    let _ ← Plan.need (p = t.actor ∧ c ∈ (e.board p).zones .hand) "must be set"
    if ((e.board p).zones .support).length ≥ 5 then
      return ← .question "immediate use with full support area"
    e.setSupport p c
  let paid ← f.pay p s.cost a.cost
  return (paid, w.after ⟨w.pending.length, a, a.targets.map e.ref, s.ops, false⟩)

theorem respond_candidate {e : Edit cfg b} {t : Turn} {w : Window} {a : Reply}
    {u : Edit cfg b × Window} (h : (e.respond t w a).eval = .ok u) :
    e.candidate t w = true := by
  simp only [respond, Plan.need, requireSupport, Bind.bind, Plan.bind, Plan.eval] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  next src =>
    apply List.any_eq_true.mpr
    refine ⟨a.card, src, ?_⟩
    split at h
    · next s data =>
      simp only [Plan.bind, Plan.eval] at h
      split at h <;> try contradiction
      next eligible =>
        simp only [data, Option.any, Bool.and_eq_true]
        refine ⟨eligible, checkTargets_exists (w := w) (a := a) ?_⟩
        rw [Plan.eval_bind] at h
        split at h <;> first | contradiction | assumption
    · split at h <;> simp [Plan.deny, Plan.bind, Plan.eval] at h

end NarutoCard.Edit
