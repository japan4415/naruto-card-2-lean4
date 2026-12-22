import NarutoCard.Game.AnswerCoverage
import NarutoCard.Game.TwinCoverage

namespace NarutoCard
variable {cfg : Config} {s : GameState} {p : Seat} {r : Request}

def Request.Known (cfg : Config) (b : Board) (p : Seat) (r : Request) (a : Answer) : Prop :=
  match r, a with
  | .conditionalBlock _, .card c =>
    (Edit.begin cfg b).present c.owner c = true → (b p).zones .deck ≠ []
  | .twin src, .search z c _ =>
    ((z = .deck ∨ z = .trash) ∧ c ∈ (b p).zones z) → Edit.TwinKnown cfg src c z
  | .named name, .search z c _ =>
    ((z = .deck ∨ z = .trash) ∧ c ∈ (b p).zones z) →
      ∃ printed, (cfg.card c).bind CardDef.printedName = some printed ∧
        (printed = name → z = .deck → cfg.rulings.shuffleSearch.isSome = true)
  | _, _ => True

theorem Reachable.choice_covered_iff (reach : Reachable cfg s) (phase : s.control = .choose p r)
    (other : defeated .demo s.board p.other = false) (a : Answer) :
    Covered cfg s (.play p (.answer a)) ↔ r.Known cfg s.board p a := by
  rw [reach.answer_covered_iff phase other]
  have wf := reachable_wf reach
  cases r <;> cases a
  case twin.search => exact Edit.twin_covered_iff wf.1 ..
  case named.search => exact Edit.named_covered_iff wf.1 ..
  case inspect.place q bottom =>
    obtain ⟨c, xs, deck⟩ := List.exists_cons_of_ne_nil (wf.inspection phase).1
    obtain ⟨f, eq, _⟩ := (Edit.begin cfg s.board).inspect_result s.turn q (p := p) deck bottom
    exact iff_of_true (Plan.eval_ok.mp eq).covered trivial
  case hand.card dst c =>
    simp only [Edit.answer, Edit.selectHand, Edit.move_covered, Request.Known]
  case conditionalBlock.card trait c =>
    simp only [Edit.answer, Plan.need, Plan.bind, Bind.bind, Plan.Covered, Request.Known]
    apply forall_congr'
    intro _
    cases deck : (s.board p).zones .deck with
    | nil => simp [Edit.revealTop, Edit.begin, deck, Plan.bind, Plan.Covered]
    | cons top xs =>
      have mem : top ∈ (s.board p).zones .deck := by simp [deck]
      obtain ⟨d, card⟩ := (wf.1 p).1.defined ((wf.1 p).registered mem)
      simp [Edit.revealTop, Edit.begin, deck, Plan.bind, card, Plan.printed, Pure.pure]
      split <;> trivial
  all_goals simp [Edit.answer, Request.Known, Plan.need, Plan.deny, Plan.Covered, Bind.bind,
    Plan.bind, Pure.pure]

theorem Reachable.choice_covered (reach : Reachable cfg s) (phase : s.control = .choose p r)
    (other : defeated .demo s.board p.other = false) (i : Input)
    (known : ∀ a, i = .play p (.answer a) → r.Known cfg s.board p a) : Covered cfg s i := by
  cases h : i.routed s.turn s.control with
  | false => exact covered_unrouted cfg h
  | true =>
    cases i with
    | auto => simp [Input.routed, phase, Control.player] at h
    | play who act =>
      cases act <;> simp [Input.routed, phase] at h
      next a =>
        subst who
        exact (reach.choice_covered_iff phase other a).mpr (known a rfl)

end NarutoCard
