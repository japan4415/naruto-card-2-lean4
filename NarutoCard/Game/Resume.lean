import NarutoCard.Game.DrawCoverage
import NarutoCard.Game.QueueReady

namespace NarutoCard
variable {cfg : Config} {s : GameState} {i : Input} {q : Queue} {p : Seat}

/-- Once a choice has produced an edit and a valid return point, the
    only open question at this boundary in the demo is simultaneous loss. -/
theorem covered_resume_iff {e : Edit cfg s.board} {c : Control}
    (demo : cfg.edition = .demo) (action : (s.actions cfg i).eval = .ok (e, c))
    (checked : c.adjudicated = true) (valid : c.valid cfg s.afterTurn e.board = true) :
    Covered cfg s i ↔ ∃ who, defeated .demo e.board who = false := by
  constructor
  · intro known
    by_cases left : defeated .demo e.board .first = false
    · exact ⟨_, left⟩
    by_cases right : defeated .demo e.board .second = false
    · exact ⟨_, right⟩
    have finish : conclude cfg e.board c = .question "simultaneous defeat" := by
      simp at left right
      cases c <;> simp [Control.adjudicated] at checked <;>
        simp [conclude, adjudicate, demo, left, right]
    exact False.elim (not_covered_iff.mpr (.inl ⟨"simultaneous defeat", by
      simp [step, rules, Bind.bind, Plan.eval_bind, action, finish, Plan.eval]⟩) known)
  · rintro ⟨_, survivor⟩
    exact covered_with_survivor demo action survivor valid

theorem Queue.next_checked (q : Queue) : q.next.adjudicated = true := by
  unfold next
  split
  · rfl
  · split <;> rfl

theorem Queue.Ready.reboard {b b' : Board} {t : Turn} (ready : q.Ready cfg t b)
    (same : ∀ a ∈ q.pending, a.committed b = true → a.committed b' = true) :
    q.Ready cfg t b' := by
  obtain ⟨attack, serial, ids, text, cards, costs, committed⟩ := ready
  exact ⟨attack, serial, ids, text, cards, costs, List.all_eq_true.mpr
    fun a mem => same a mem (List.all_eq_true.mp committed a mem)⟩

theorem WellFormed.inspection (wf : WellFormed cfg s)
    (phase : s.control = .choose p (.inspect q)) :
    (s.board p).zones .deck ≠ [] ∧ q.Ready cfg s.turn s.board := by
  have valid := wf.2
  simp only [phase, Control.valid_spec, Control.aligned, Bool.and_eq_true,
    decide_eq_true_eq, Control.activations, Control.ids] at valid
  exact ⟨by simpa using valid.1.1.1, valid.1.1.2, valid.1.2, valid.2⟩

end NarutoCard
