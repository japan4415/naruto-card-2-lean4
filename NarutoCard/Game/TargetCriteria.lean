import NarutoCard.Game.SetCoverage

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board} {e : Edit cfg b} {w : Window} {r : Reply} {ts : Targets}

def TargetsLegal (e : Edit cfg b) (w : Window) (r : Reply) : Targets → Prop
  | .none => r.targets = [] ∧ r.against = none
  | .rested limit => r.against = none ∧ r.targets.Nodup ∧ r.targets.length ≤ limit ∧
      ∀ c ∈ r.targets, e.rested c = true
  | .character allowEX => ∃ c, r.targets = [c] ∧ r.against = none ∧
      c ∈ (e.board c.owner).zones .field ∧ (allowEX = true ∨ cfg.isKind c .character = true)
  | .opponentSupport => ∃ serial, r.against = some serial ∧ r.targets = [] ∧
      ∃ a, w.pending.head? = some a ∧ a.serial = serial ∧
        a.reply.card.owner ≠ w.priority ∧ a.negated = false

theorem targets_covered (e : Edit cfg b) (w : Window) (r : Reply) (ts : Targets) :
    (e.checkTargets w r ts).Covered := by
  cases ts <;> simp [checkTargets, Plan.need, Bind.bind, Plan.bind, Plan.Covered, Pure.pure]
  all_goals split <;> simp [Plan.deny, Plan.Covered]

theorem targets_iff (e : Edit cfg b) (w : Window) (r : Reply) (ts : Targets) :
    (e.checkTargets w r ts).eval = .ok () ↔ e.TargetsLegal w r ts := by
  cases ts <;> simp only [checkTargets, TargetsLegal, Plan.need, Bind.bind, Plan.bind,
    Plan.eval, Pure.pure]
  case none | rested => split <;> simp_all
  case character allowEX =>
    cases r.targets with
    | nil => simp [Plan.deny, Plan.eval]
    | cons c tail =>
      cases tail
      · cases allowEX <;> simp [Plan.eval]
      · simp [Plan.deny, Plan.eval]
  case opponentSupport =>
    cases r.against with
    | none => simp [Plan.deny, Plan.eval]
    | some serial =>
      cases w.pending.head? <;> simp [Plan.eval, and_assoc]

theorem TargetsLegal.valid (hb : Board.OK cfg b) (h : e.TargetsLegal w r ts) :
    ts.shape r = true ∧ r.targets.Nodup ∧
    ∀ c ∈ r.targets, c ∈ (cfg.roster c.owner).all := by
  cases ts <;> simp only [TargetsLegal] at h
  case none => simp [Targets.shape, h.1, h.2]
  case character =>
    obtain ⟨c, eq, no, mem, _⟩ := h
    simp [Targets.shape, eq, no, (e.keep hb c.owner).registered mem]
  case rested =>
    obtain ⟨no, nd, count, all⟩ := h
    refine ⟨by simp [Targets.shape, count, no], nd, ?_⟩
    intro c mem
    have rested := all c mem
    simp [Edit.rested] at rested
    exact (e.keep hb _).registered rested.1
  case opponentSupport =>
    obtain ⟨_, id, empty, _⟩ := h
    simp [Targets.shape, id, empty]

end NarutoCard.Edit
