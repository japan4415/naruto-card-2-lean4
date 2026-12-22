import NarutoCard.Game.ActivationPayment
import NarutoCard.Game.EXChoice

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board} {e f : Edit cfg b} {t : Turn}
    {id : EffectId} {cost : List CardId} {target : Option CardId} {ctrl : Control}

theorem cycle_other {dst : Destination} (ok : (e.cycle t dst).eval = .ok (f, ctrl)) :
    f.board t.actor.other = e.board t.actor.other ∧
    ctrl.valid cfg t f.board = true ∧ (∀ who r, ctrl = .choose who r → who = t.actor) := by
  obtain ⟨g, drawn, result⟩ := Plan.eval_bind_ok.mp ok
  have ne : t.actor.other ≠ t.actor := by cases t.actor <;> decide
  have same : g.board t.actor.other = e.board t.actor.other := by
    simp [(draw_effect drawn).2, Board.set, ne]
  have hand : (Control.choose t.actor (.hand dst)).valid cfg t g.board = true := by
    simp [Control.valid, Control.aligned, Control.ids, Control.activations, draw_one_hand drawn]
  split at result
  · obtain ⟨_, _, last⟩ := Plan.eval_bind_ok.mp result
    split at last <;> cases last
    · exact ⟨same, rfl, by simp⟩
    · exact ⟨same, hand, by simp⟩
  · cases result
    exact ⟨same, hand, by simp⟩

theorem useMain_other (hb : Board.OK cfg b) (ok : (e.useMain t id cost target).eval = .ok (f, ctrl)) :
    f.board t.actor.other = e.board t.actor.other ∧
    ctrl.valid cfg t f.board = true ∧ (∀ who r, ctrl = .choose who r → who = t.actor) := by
  obtain ⟨⟨g, effect⟩, used, result⟩ := Plan.eval_bind_ok.mp ok
  have other := (activate_sides hb used).1
  have ne : t.actor.other ≠ t.actor := by cases t.actor <;> decide
  dsimp only at result
  split at result
  · obtain ⟨_, boost, eq⟩ := Plan.eval_bind_ok.mp result
    cases eq
    simp only [strengthen, Plan.need, Bind.bind, Plan.bind, Pure.pure, Plan.eval] at boost
    split at boost <;> try contradiction
    split at boost <;> try contradiction
    next own =>
      cases boost
      simp at own
      exact ⟨by simp [addPower, status, info, Board.set, own, ne, other], rfl, by simp⟩
  · have cycle := cycle_other result
    exact ⟨cycle.1.trans other, cycle.2⟩
  · obtain ⟨_, _, eq⟩ := Plan.eval_bind_ok.mp result
    cases eq
    have own := (e.keep hb t.actor).1.2.1 (cfg.roster t.actor).summon (by simp [Roster.all])
    exact ⟨by simp [status, info, Board.set, own, ne, other], rfl, by simp⟩
  · contradiction

theorem main_choice {act : Action} {p : Seat} {r : Request}
    (hb : Board.OK cfg b) (ok : (e.mainAction t act).eval = .ok (f, .choose p r)) :
    p = t.actor ∧ f.board p.other = e.board p.other := by
  cases act <;> simp only [mainAction, Bind.bind, Plan.eval_bind_ok, Plan.eval, Pure.pure,
    Outcome.ok.injEq, Prod.mk.injEq, Plan.deny, ↓reduceDIte, reduceCtorEq, and_false,
    exists_false] at ok
  case summon =>
    obtain ⟨_, played, rfl, choice⟩ := ok
    unfold onEntry at choice
    split at choice <;> cases choice
    exact ⟨rfl, (summon_effect hb played).2.2.1⟩
  case ex =>
    obtain ⟨same, _, _, choice⟩ := playEX_other hb ok
    cases choice
    exact ⟨rfl, same⟩
  case main =>
    obtain ⟨same, _, who⟩ := useMain_other hb ok
    have actor := who _ _ rfl
    exact ⟨actor, actor.symm ▸ same⟩
  case singleEX =>
    obtain ⟨same, _, who⟩ := playSingle_other ok
    have actor := who _ _ rfl
    exact ⟨actor, actor.symm ▸ same⟩

end NarutoCard.Edit
