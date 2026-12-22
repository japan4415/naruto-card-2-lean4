import NarutoCard.Game.EntryTiming

namespace NarutoCard
variable {cfg : Config} {s : GameState} {b : Board}

namespace Edit

private theorem single_finish (hb : Board.OK cfg b) (e : Edit cfg b) (t : Turn)
    (c x : CardId) (effect : SingleEntry)
    (hand : c ∈ (e.board t.actor).zones .hand) (field : x ∈ (e.board t.actor).zones .field) :
    ((e.move t.actor .field .trash x).bind fun f =>
      ((f.note (.exCost [x])).enter t t.actor .hand c).bind fun g =>
        g.singleEntry t effect).Covered ↔ EntryKnown cfg ((e.board t.actor).zones .deck) effect := by
  obtain ⟨f, moved⟩ := (e.move_possible t.actor .field .trash x).mpr
    ⟨by decide, field, by simpa [Zones.transfer] using (e.keep hb t.actor).2.2.2.2⟩
  have before : c ∈ ((f.note (.exCost [x])).board t.actor).zones .hand := by
    simpa [note, (move_effect moved).1, Board.set, Zones.transfer] using hand
  obtain ⟨g, entered⟩ := (enter_iff hb (f.note (.exCost [x])) t t.actor .hand c false).mpr
    ⟨by decide, before⟩
  rw [Plan.covered_after_ok moved, Plan.covered_after_ok entered, singleEntry_covered_iff hb]
  simp [(enter_effect entered).2.2.1, note, (move_effect moved).1, Board.set, Zones.transfer]

def SingleKnown (e : Edit cfg b) (t : Turn) (c x : CardId) : Prop :=
  (cfg.isKind c .ex = true ∧ c ∈ (e.board t.actor).zones .hand) →
  ((cfg.card c).bind CardDef.ex).isNone = true →
  ∃ req, (cfg.card c).bind CardDef.singleEX = some req ∧
    (x ∈ (e.board t.actor).zones .field →
      let entry := EntryKnown cfg ((e.board t.actor).zones .deck) req.2
      if req.1 > 0 then e.PowerKnown x ∧
        (∀ stats, (e.offense x).Allows stats → req.1 ≤ stats.power → entry)
      else entry)

theorem playSingle_covered_iff (hb : Board.OK cfg b) (e : Edit cfg b) (t : Turn) (c x : CardId) :
    (e.playSingle t c x).Covered ↔ e.SingleKnown t c x := by
  simp only [SingleKnown, playSingle, Plan.need, Bind.bind, Plan.bind, Plan.Covered]
  apply forall_congr'
  intro valid
  apply forall_congr'
  intro _
  cases req : (cfg.card c).bind CardDef.singleEX with
  | none => simp [Plan.printed, Plan.bind, Plan.Covered]
  | some pair =>
    obtain ⟨n, effect⟩ := pair
    simp only [Plan.printed, Plan.bind, Plan.Covered, Option.some.injEq, exists_eq_left']
    apply forall_congr'
    intro field
    have done := single_finish hb e t c x effect valid.2 field
    by_cases pos : n > 0
    · simp only [pos, ↓reduceIte, Plan.covered_bind_iff, offense_covered_iff,
        Plan.Covered, Plan.eval_ok, done]
    · simp only [pos, ↓reduceIte, done]

end Edit

theorem Reachable.single_covered_iff (reach : Reachable cfg s) (phase : s.control = .phase .main)
    (c x : CardId) :
    Covered cfg s (.play s.turn.actor (.singleEX c x)) ↔
      (Edit.begin cfg s.board).SingleKnown s.turn c x := by
  rw [← Edit.playSingle_covered_iff (reachable_wf reach).1]
  refine ⟨fun h => h.main_action phase, fun known => ?_⟩
  apply reach.main_covered phase _ (.singleEX c x) known
  intro e ctrl ok
  simp only [Edit.mainAction] at ok
  obtain ⟨same, valid, _⟩ := Edit.playSingle_other ok
  exact ⟨same, valid⟩

end NarutoCard
