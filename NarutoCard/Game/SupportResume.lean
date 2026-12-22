import NarutoCard.Game.ResolutionQueue
import NarutoCard.Game.ResolutionChoice
import NarutoCard.Game.DeclarationCoverage

namespace NarutoCard
variable {cfg : Config} {s : GameState} {a : Activation} {q : Queue}

theorem Queue.Ready.inspect {b : Board} {p : Seat} {t : Turn} (ready : q.Ready cfg t b)
    (deck : (b p).zones .deck ≠ []) :
    (Control.choose p (.inspect q)).valid cfg t b = true := by
  rw [Control.valid_spec]
  exact ⟨by simp [Control.aligned, deck, ready.1, ready.2.1], ready.2.2⟩

/-- Adjudication, inspection and control checks add no gaps once this
    activation can be decided. No condition on later operations is needed. -/
theorem Reachable.resolveSupport_covered_iff (reach : Reachable cfg s)
    (phase : s.control = .resolving a q) :
    Covered cfg s .auto ↔ ((Edit.begin cfg s.board).resolveSupport s.turn a q).Covered := by
  constructor
  · intro known
    have action := Plan.Covered.left known
    simp only [GameState.actions, phase, Edit.automatic, Bind.bind] at action
    exact action.left
  · intro known
    have wf := reachable_wf reach
    have live := reach.live (by rw [phase]; rfl)
    have initial := Queue.intact (a := a) (q := q) (cfg := cfg) (t := s.turn)
      (by rw [← phase]; exact wf.2) live
    obtain ⟨⟨f, rest⟩, ok⟩ := (Plan.decides known).resolve_right (by
      rintro ⟨_, bad⟩
      exact (Edit.resolveSupport_premises wf.1 _ _ _ _).no_reject (Plan.eval_illegal.mp bad))
    have kept := Edit.resolveSupport_intact (e := Edit.begin cfg s.board) initial ok
    have other := (Edit.resolveSupport_other ok).trans (live.survives _)
    have after : s.afterTurn = s.turn := by simp [GameState.afterTurn, phase]
    by_cases inspect : (!a.negated && (cfg.card a.reply.card).any CardDef.inspectAfterSupport) = true
    · apply covered_with_survivor (e := f) (c := .choose a.reply.card.owner (.inspect rest))
        reach.demo _ other
      · rw [after]; exact kept.ready.inspect kept.deck
      · simp only [GameState.actions, phase, Edit.automatic, Bind.bind, Plan.eval_bind, ok,
          inspect, ↓reduceIte]
        simp [kept.deck, Pure.pure, Plan.eval]
    · apply covered_with_survivor (e := f) (c := rest.next) reach.demo _ other
      · rw [after]; exact kept.ready.next
      · simp only [GameState.actions, phase, Edit.automatic, Bind.bind, Plan.eval_bind, ok,
          inspect]
        rfl

end NarutoCard
