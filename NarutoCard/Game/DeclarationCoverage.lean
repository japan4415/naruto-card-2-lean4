import NarutoCard.Game.PowerCoverage
import NarutoCard.Game.SetCoverage
import NarutoCard.Rules.Declaration

namespace NarutoCard
variable {cfg : Config} {b : Board} {s : GameState}

theorem Plan.Covered.right {α β : Type} {p : Plan α} {f : α → Plan β} {a : α}
    (h : (p.bind f).Covered) (ok : p.Allows a) : (f a).Covered := by
  induction ok with
  | give => exact h
  | check hp _ ih => exact ih (h hp)

theorem Covered.main_action {a : Action}
    (covered : Covered cfg s (.play s.turn.actor a)) (phase : s.control = .phase .main) :
    ((Edit.begin cfg s.board).mainAction s.turn a).Covered := by
  have action := Plan.Covered.left covered
  simp only [GameState.actions, phase, Edit.play, Plan.need, Control.player, Bind.bind,
    Plan.bind, Plan.Covered] at action
  exact action trivial

namespace Edit

/-- Only a new arrival that passes the ordinary checks needs a haste
    decision. Only an actual use of haste can require a first-turn ruling. -/
def DeclarationKnown (e : Edit cfg b) (t : Turn) (src dst : CardId) : Prop :=
  e.present t.actor src = true → e.present t.actor.other dst = true →
  (e.read src).orientation = .active → (e.read src).blockedTurn ≠ some t.number →
  (dst = (cfg.roster t.actor.other).leader ∨ (e.read dst).orientation = .rested) →
  (e.read src).entered = t.number →
    e.HasteKnown src ∧
    ((e.haste src).Allows true → t.personal = 1 → cfg.rulings.firstHaste.isSome = true)

theorem declare_covered (e : Edit cfg b) (t : Turn) (src dst : CardId)
    (known : e.DeclarationKnown t src dst) : (e.declare t src dst).Covered := by
  simp only [declare, Plan.need, Bind.bind, Plan.bind, Pure.pure, Plan.Covered, beq_iff_eq]
  intro units active free target
  split
  · next fresh =>
    obtain ⟨haste, ruling⟩ := known units.1 units.2 active free target fresh
    apply ((haste_covered_iff ..).mpr haste).bind
    intro rush ok
    intro used
    subst rush
    split
    · next first =>
      have answer := ruling (Plan.eval_ok.mp ok) first
      cases h : cfg.rulings.firstHaste with
      | none => simp [h] at answer
      | some v => simp [Plan.known, Plan.bind, Plan.Covered]
    · trivial
  · intro _; trivial

theorem declare_covered_iff (e : Edit cfg b) (t : Turn) (src dst : CardId) :
    (e.declare t src dst).Covered ↔ e.DeclarationKnown t src dst := by
  refine ⟨?_, e.declare_covered t src dst⟩
  intro pre left right active free target fresh
  simp only [declare, Plan.need, Bind.bind, Plan.bind, Pure.pure, Plan.Covered,
    beq_iff_eq, fresh, ↓reduceIte] at pre
  have haste := pre ⟨left, right⟩ active free target
  refine ⟨(haste_covered_iff ..).mp haste.left, ?_⟩
  intro rush first
  have known := haste.right rush
  simp only [Plan.Covered, first, ↓reduceIte] at known
  cases ans : cfg.rulings.firstHaste with
  | none => simp [ans, Plan.known, Plan.bind, Plan.Covered] at known
  | some => rfl

theorem present_registered {e : Edit cfg b} {p : Seat} {c : CardId}
    (hb : Board.OK cfg b) (present : e.present p c = true) :
    c ∈ (cfg.roster p).all := by
  simp [Edit.present] at present
  rcases present with rfl | mem
  · simp [Roster.all]
  · exact (e.keep hb p).registered mem

end Edit

theorem Reachable.attack_covered (reach : Reachable cfg s) (phase : s.control = .phase .main)
    (p : Seat) (src dst : CardId)
    (known : (Edit.begin cfg s.board).DeclarationKnown s.turn src dst) :
    Covered cfg s (.play p (.attack src dst)) := by
  have hb := (reachable_wf reach).1
  apply reach.main_covered phase
  · apply (Edit.declare_covered _ _ _ _ known).bind
    rintro ⟨_, _⟩ _; trivial
  · intro e ctrl ok
    simp only [Edit.mainAction, Bind.bind, Plan.eval_bind, Pure.pure, Plan.eval] at ok
    split at ok <;> try contradiction
    next pair success =>
      rcases pair with ⟨f, a⟩
      cases ok
      obtain ⟨legal, result⟩ := (Edit.declare_spec ..).mp success
      cases result
      have own := Edit.present_owner hb legal.1
      have opp := Edit.present_owner hb legal.2.1
      have left := Edit.present_registered hb legal.1
      have right := Edit.present_registered hb legal.2.1
      have ne : s.turn.actor.other ≠ s.turn.actor := by cases s.turn.actor <;> decide
      constructor
      · simp [Edit.rest, Edit.status, Edit.info, Edit.begin, Board.set, own, ne]
      · simp [Control.valid, Control.aligned, Attack.aligned, Control.ids, Attack.ids,
          Control.activations, Edit.ref, own, opp, left, right]

theorem Reachable.attack_covered_iff (reach : Reachable cfg s)
    (phase : s.control = .phase .main) (src dst : CardId) :
    Covered cfg s (.play s.turn.actor (.attack src dst)) ↔
      (Edit.begin cfg s.board).DeclarationKnown s.turn src dst := by
  exact ⟨fun h => (Edit.declare_covered_iff ..).mp (Plan.Covered.left (h.main_action phase)),
    reach.attack_covered phase _ _ _⟩

end NarutoCard
