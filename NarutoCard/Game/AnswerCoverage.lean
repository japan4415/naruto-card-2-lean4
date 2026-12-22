import NarutoCard.Game.InspectCoverage
import NarutoCard.Game.AnswerOpponent
import NarutoCard.Game.DeclarationCoverage

namespace NarutoCard
variable {cfg : Config} {s : GameState} {p : Seat} {r : Request}

def Request.resume : Request → Control
  | .inspect q => q.next
  | _ => .phase .main

private theorem choice_actions (cfg : Config) (phase : s.control = .choose p r) (a : Answer) :
    s.actions cfg (.play p (.answer a)) =
      Plan.check (some p = some p) "wrong player or automatic step" (fun _ =>
        ((Edit.begin cfg s.board).answer s.turn p r a).bind
          (fun f => .give (f, r.resume))) := by
  cases r <;> simp only [GameState.actions, phase] <;> rfl

/-- For a choice that finishes an effect, the opponent's survival
    suffices to reduce the entire step to the local decision. -/
theorem Reachable.answer_covered_iff (reach : Reachable cfg s) (phase : s.control = .choose p r)
    (other : defeated .demo s.board p.other = false) (a : Answer) :
    Covered cfg s (.play p (.answer a)) ↔
      ((Edit.begin cfg s.board).answer s.turn p r a).Covered := by
  constructor
  · intro known
    have act := Plan.Covered.left known
    rw [choice_actions cfg phase] at act
    exact (act rfl).left
  · intro known
    have result := congrArg Plan.eval (choice_actions cfg phase a)
    simp only [Plan.eval, ↓reduceDIte, Plan.eval_bind] at result
    rcases Plan.decides known with ⟨f, ok⟩ | ⟨_, bad⟩
    · have action : (s.actions cfg (.play p (.answer a))).eval = .ok (f, r.resume) := by
        simp [result, ok]
      have alive := (Edit.answer_other ok).trans other
      apply covered_with_survivor reach.demo action alive
      rw [show s.afterTurn = s.turn by simp [GameState.afterTurn, phase]]
      cases r <;> try rfl
      case inspect q =>
        obtain ⟨nonempty, ready⟩ := (reachable_wf reach).inspection phase
        obtain ⟨c, xs, deck⟩ := List.exists_cons_of_ne_nil nonempty
        cases a <;> try contradiction
        next bottom =>
          obtain ⟨g, eq, _, keep, _⟩ := (Edit.begin cfg s.board).inspect_result
            s.turn q (p := p) deck bottom
          cases Outcome.ok.inj (ok.symm.trans eq)
          exact (ready.reboard fun a _ h => (keep a).trans h).next
    · exact (reject_action_iff.mpr (by rw [result, bad])).covered

end NarutoCard
