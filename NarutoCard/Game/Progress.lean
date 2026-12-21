import NarutoCard.Game.Replay

namespace NarutoCard

/-- Mandatory premises, independent of whether the required rulings or
    printed data are known. In particular a question is not a prohibition. -/
def Plan.Premises {α : Type} : Plan α → Prop
  | .give _ | .question _ | .missing _ => True
  | @Plan.check _ P _ _ k => P ∧ ∀ h : P, (k h).Premises

theorem Plan.Premises.bind {α β : Type} {p : Plan α} (hp : p.Premises)
    {f : α → Plan β} (hf : ∀ a, (f a).Premises) : (p.bind f).Premises := by
  induction p with
  | give x => exact hf x
  | check P _ k ih => exact ⟨hp.1, fun h => ih h (hp.2 h)⟩
  | _ => trivial

theorem Plan.Premises.no_reject {α : Type} {p : Plan α} {r : String}
    (h : p.Premises) (bad : p.Rejects r) : False := by
  induction bad with
  | here neg => exact neg h.1
  | later hp _ ih => exact ih (h.2 hp)

def fallback (cfg : Config) (s : GameState) : Input :=
  match s.control with
  | .phase .main => .play s.turn.actor .endMain
  | .window w => .play w.priority .pass
  | .choose p (.inspect _) => .play p (.answer (.place false))
  | .choose p (.twin _) | .choose p (.named _) => .play p (.answer .skip)
  | .choose p (.block _) | .choose p (.conditionalBlock _) => .play p (.answer (.card (cfg.roster p.other).leader))
  | .choose p (.hand _) =>
    .play p (.answer (.card (((s.board p).zones .hand).headD (cfg.roster p).leader)))
  | _ => .auto

/-- Local preconditions of a forced effect, e.g. a choice still has a
    legal target. Ordinary phases and passing require no such hypothesis. -/
def PendingReady (cfg : Config) (s : GameState) : Prop :=
  match s.control with
  | .choose .. | .resolving .. | .combat .. => (s.actions cfg (fallback cfg s)).Premises
  | _ => True

def Playing (s : GameState) : Prop := ∀ p, s.control ≠ .won p

theorem fallback_premises {cfg : Config} {s : GameState} (live : Playing s)
    (ready : PendingReady cfg s) : (s.actions cfg (fallback cfg s)).Premises := by
  cases h : s.control with
  | won p => exact False.elim (live p h)
  | choose | resolving | combat => simpa only [PendingReady, h] using ready
  | phase p =>
    cases p <;> simp [fallback, GameState.actions, h, Edit.play, Edit.automatic,
      Edit.mainAction, Control.player, Plan.need, Plan.known, Edit.draw, Bind.bind,
      Pure.pure, Plan.bind, Plan.Premises]
    repeat' first | split | simp [Plan.bind, Plan.Premises]
  | declared a =>
    simp [fallback, GameState.actions, h, Edit.automatic, Edit.openWindow, Plan.known,
      Bind.bind, Pure.pure]
    repeat' first | split | simp [Plan.bind, Plan.Premises]
  | window w =>
    simp [fallback, GameState.actions, h, Edit.play, Control.player, Plan.need, Window.pass,
      Window.close, Plan.known, Bind.bind, Pure.pure, Plan.bind, Plan.Premises]
    repeat' first | split | simp [Plan.bind, Plan.Premises]

theorem conclude_premises (cfg : Config) (b : Board) (c : Control) :
    (conclude cfg b c).Premises := by
  cases c <;> simp [conclude, adjudicate, Plan.Premises] <;>
    repeat' first | split | simp [Plan.Premises]

theorem progress {cfg : Config} {s : GameState} (live : Playing s)
    (ready : PendingReady cfg s) (covered : Covered cfg s (fallback cfg s)) :
    ∃ t, Step cfg s (fallback cfg s) t := by
  rcases covered_decides covered with ⟨t, ok⟩ | ⟨reason, bad⟩
  · exact ⟨t, step_sound ok⟩
  · have all : (rules cfg s (fallback cfg s)).Premises := by
      apply (fallback_premises live ready).bind
      rintro ⟨e, c⟩
      apply (conclude_premises cfg e.board c).bind
      intro ctrl
      split <;> trivial
    exact False.elim (all.no_reject (illegal_sound bad))

theorem reachable_progress {cfg : Config} {s : GameState} (start : Reachable cfg s)
    (live : Playing s) (ready : PendingReady cfg s)
    (covered : Covered cfg s (fallback cfg s)) :
    ∃ i t, Step cfg s i t ∧ WellFormed cfg t := by
  obtain ⟨t, h⟩ := progress live ready covered
  exact ⟨_, t, h, step_preserves (reachable_wf start) h⟩

end NarutoCard
