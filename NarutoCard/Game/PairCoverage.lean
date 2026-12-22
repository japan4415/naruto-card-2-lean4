import NarutoCard.Game.LeaderCoverage

namespace NarutoCard
variable {cfg : Config} {s : GameState} {b : Board}

namespace Edit

theorem enter_covered (e : Edit cfg b) (t : Turn) (p : Seat) (src : Zone)
    (c : CardId) (muted : Bool) : (e.enter t p src c muted).Covered := by
  simp [enter, move, Plan.need, Bind.bind, Pure.pure, Plan.bind, Plan.Covered]

def PairKnown (e : Edit cfg b) (p : Seat) (x y : CardId) (n : Nat) : Prop :=
  x ≠ y → (x ∈ (e.board p).zones .field ∧ y ∈ (e.board p).zones .field) →
    0 < n → e.PowerKnown x ∧ e.PowerKnown y

theorem pair_covered_iff (e : Edit cfg b) (p : Seat) (x y : CardId) (n : Nat) :
    (e.sacrifice p x y n).Covered ↔ e.PairKnown p x y n := by
  simp only [PairKnown, sacrifice, Plan.need, Bind.bind, Plan.bind, Plan.Covered]
  apply forall_congr'
  intro _
  apply forall_congr'
  intro _
  by_cases pos : 0 < n
  · simp only [pos, ↓reduceIte, forall_const, Plan.covered_bind_iff, offense_covered_iff]
    apply and_congr_right
    intro left
    obtain ⟨a, ok⟩ := (Plan.decides ((offense_covered_iff ..).mpr left)).resolve_right
      (by rintro ⟨_, bad⟩; exact (e.offense_premises x).no_reject (Plan.eval_illegal.mp bad))
    constructor
    · intro known
      exact (known a ok).1
    · intro right _ _
      exact ⟨right, by simp [move, Plan.need, Plan.bind, Plan.Covered, Pure.pure, Bind.bind]⟩
  · simp [pos, move, Plan.need, Plan.bind, Plan.Covered, Pure.pure, Bind.bind]

def EXKnown (e : Edit cfg b) (t : Turn) (c x y : CardId) : Prop :=
  (cfg.isKind c .ex = true ∧ c ∈ (e.board t.actor).zones .hand) →
  ((cfg.card c).bind CardDef.singleEX).isNone = true →
  ∃ req, (cfg.card c).bind CardDef.ex = some req ∧ e.PairKnown t.actor x y req.minimumPower

theorem playEX_covered_iff (e : Edit cfg b) (t : Turn) (c x y : CardId) :
    (e.playEX t c x y).Covered ↔ e.EXKnown t c x y := by
  simp only [EXKnown, playEX, Plan.need, Bind.bind, Plan.bind, Plan.Covered]
  apply forall_congr'
  intro _
  apply forall_congr'
  intro _
  cases req : (cfg.card c).bind CardDef.ex with
  | none => simp [Plan.printed, Plan.bind, Plan.Covered]
  | some d =>
    simp [Plan.printed, Plan.bind, Plan.covered_bind_iff, pair_covered_iff, enter_covered,
      Pure.pure, Plan.Covered]

end Edit

theorem Reachable.ex_covered_iff (reach : Reachable cfg s) (phase : s.control = .phase .main)
    (c x y : CardId) :
    Covered cfg s (.play s.turn.actor (.ex c x y)) ↔
      (Edit.begin cfg s.board).EXKnown s.turn c x y := by
  rw [← Edit.playEX_covered_iff]
  refine ⟨fun h => h.main_action phase, fun known => ?_⟩
  apply reach.main_covered phase _ (.ex c x y) known
  intro e ctrl ok
  simp only [Edit.mainAction] at ok
  obtain ⟨same, safe, _⟩ := Edit.playEX_other (reachable_wf reach).1 ok
  exact ⟨same, safe⟩

end NarutoCard
