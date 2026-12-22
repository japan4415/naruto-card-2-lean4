import NarutoCard.Game.ActivationCriteria
import NarutoCard.Game.MainChoice
import NarutoCard.Game.DeclarationCoverage

namespace NarutoCard
variable {cfg : Config} {s : GameState} {b : Board}

theorem Plan.covered_bind_iff {α β : Type} {p : Plan α} {f : α → Plan β} :
    (p.bind f).Covered ↔ p.Covered ∧ (∀ a, p.eval = .ok a → (f a).Covered) :=
  ⟨fun h => ⟨h.left, fun _ ok => h.right (eval_ok.mp ok)⟩, fun h => h.1.bind h.2⟩

namespace Edit

theorem cycle_covered_iff (e : Edit cfg b) (t : Turn) (dst : Destination) :
    (e.cycle t dst).Covered ↔
      (e.board t.actor).zones .deck ≠ [] ∧
      (((e.board t.actor).zones .deck).length = 1 → cfg.rulings.loseDuringEffect.isSome = true) := by
  cases deck : (e.board t.actor).zones .deck with
  | nil => simp [cycle, draw, deck, Bind.bind, Plan.bind, Plan.Covered]
  | cons x tail =>
    cases tail <;> simp [cycle, draw, deck, dealMore, Bind.bind, Plan.bind, Plan.Covered,
      Board.set, Pure.pure]
    cases cfg.rulings.loseDuringEffect with
    | none => simp [Plan.known, Plan.bind, Plan.Covered]
    | some v => cases v <;> simp [Plan.known, Plan.bind, Plan.Covered]

private theorem boost_covered (e : Edit cfg b) (t : Turn) (c : CardId) (n : Nat) :
    ((e.strengthen t c n).bind fun g => .give (g, Control.phase .main)).Covered ↔
      (c ∈ (e.board c.owner).zones .field → c.owner = t.actor) := by
  by_cases h : c.owner = t.actor <;>
    simp [strengthen, Plan.need, Bind.bind, Pure.pure, Plan.bind, Plan.Covered, h]

def MainKnown (e : Edit cfg b) (t : Turn) (id : EffectId) (cost : List CardId)
    (target : Option CardId) : Prop :=
  e.ActivationKnown t id ∧
  ∀ a, e.CanActivate t id cost a →
    match a.effect, target with
    | .boost _, some c => c ∈ (e.board c.owner).zones .field → c.owner = t.actor
    | .cycle _, none => (e.board t.actor).zones .deck ≠ [] ∧
        (((e.board t.actor).zones .deck).length = 1 → cfg.rulings.loseDuringEffect.isSome = true)
    | _, _ => True

theorem useMain_covered_iff (hb : Board.OK cfg b) (e : Edit cfg b) (t : Turn)
    (id : EffectId) (cost : List CardId) (target : Option CardId) :
    (e.useMain t id cost target).Covered ↔ e.MainKnown t id cost target := by
  simp only [useMain, Bind.bind, Plan.covered_bind_iff, activate_covered_iff, MainKnown]
  apply and_congr_right
  intro _
  have zones {f effect} (ok : (e.activate t id cost).eval = .ok (f, effect)) (who : Seat) :
      (f.board who).zones = (e.board who).zones := by
    obtain ⟨other, own, _⟩ := activate_sides hb ok
    have sides : who = t.actor ∨ who = t.actor.other := by cases who <;> cases t.actor <;> decide
    rcases sides with rfl | rfl
    · exact own
    · rw [other]
  constructor
  · intro known a can
    obtain ⟨f, effect, used⟩ := (activate_iff ..).mpr ⟨a, can⟩
    obtain ⟨d, _, text, _, rfl, _⟩ := activate_payment used
    cases Option.some.inj (text.symm.trans can.1)
    have after := known _ used
    cases value : a.effect <;> cases target <;>
      simp [value, cycle_covered_iff, boost_covered, zones used, Plan.need, Plan.deny,
        Plan.bind, Plan.Covered, Pure.pure] at after ⊢ <;> exact after
  · intro known
    rintro ⟨f, effect⟩ used
    obtain ⟨a, _, text, _, rfl, _⟩ := activate_payment used
    obtain ⟨d, can⟩ := (activate_iff ..).mp ⟨_, _, used⟩
    cases Option.some.inj (text.symm.trans can.1)
    have after := known _ can
    cases value : a.effect <;> cases target <;>
      simp [value, cycle_covered_iff, boost_covered, zones used, Plan.need, Plan.deny,
        Plan.bind, Plan.Covered, Pure.pure] at after ⊢ <;> exact after

end Edit

theorem Reachable.leader_covered_iff (reach : Reachable cfg s) (phase : s.control = .phase .main)
    (id : EffectId) (cost : List CardId) (target : Option CardId) :
    Covered cfg s (.play s.turn.actor (.main id cost target)) ↔
      (Edit.begin cfg s.board).MainKnown s.turn id cost target := by
  have hb := (reachable_wf reach).1
  rw [← Edit.useMain_covered_iff hb]
  refine ⟨fun h => h.main_action phase, fun known => ?_⟩
  apply reach.main_covered phase _ (.main id cost target) known
  intro e c ok
  obtain ⟨other, valid, _⟩ := Edit.useMain_other (f := e) (ctrl := c) (id := id)
    (cost := cost) (target := target) (e := Edit.begin cfg s.board) (t := s.turn) hb ok
  exact ⟨other, valid⟩

end NarutoCard
