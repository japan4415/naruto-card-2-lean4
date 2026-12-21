import NarutoCard.Game.Replay
import NarutoCard.Game.CombatProgress
import NarutoCard.Game.SupportProgress

namespace NarutoCard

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

private theorem leader_present {cfg : Config} {b : Board} (hb : Board.OK cfg b) (p : Seat) :
    (Edit.begin cfg b).present (cfg.roster p).leader.owner (cfg.roster p).leader = true := by
  have own := (hb p).1.2.1 (cfg.roster p).leader (by simp [Roster.all])
  simp [Edit.present, own]

theorem choice_premises {cfg : Config} {s : GameState} (wf : WellFormed cfg s)
    {p : Seat} {r : Request} (h : s.control = .choose p r) :
    (s.actions cfg (fallback cfg s)).Premises := by
  unfold GameState.actions fallback
  rw [h]
  cases r <;> simp only [Edit.play, Control.player, Bind.bind, Plan.bind, Plan.need]
  case hand dest =>
    have mem : ((s.board p).zones .hand).headD (cfg.roster p).leader ∈
        (s.board p).zones .hand := by
      have ne := wf.choice_nonempty h
      cases hlist : (s.board p).zones .hand with
      | nil => exact False.elim (ne hlist)
      | cons => simp
    refine ⟨rfl, fun _ => ?_⟩
    apply Plan.Premises.bind
    · cases dest
      · exact Edit.move_premises wf.1 (Edit.begin cfg s.board) p (dst := .deck)
          (by decide) mem (by decide)
      · exact Edit.move_premises wf.1 (Edit.begin cfg s.board) p (dst := .exile)
          (by decide) mem (by decide)
    · intro; trivial
  case inspect =>
    refine ⟨rfl, fun _ => ?_⟩
    apply Plan.Premises.bind
    · simp only [Edit.answer, Bool.false_eq_true, ↓reduceIte]
      split <;> trivial
    · intro; trivial
  case block =>
    refine ⟨rfl, fun _ => ?_⟩
    apply Plan.Premises.bind
    · exact ⟨leader_present wf.1 p.other, fun _ => trivial⟩
    · intro; trivial
  case conditionalBlock =>
    refine ⟨rfl, fun _ => ?_⟩
    apply Plan.Premises.bind
    · refine ⟨leader_present wf.1 p.other, fun _ => ?_⟩
      simp only [Bind.bind, Plan.bind]
      apply Plan.Premises.bind
      · unfold Edit.revealTop
        split <;> trivial
      · rintro ⟨f, top⟩
        apply (Plan.printed_premises _ _).bind
        intro d
        split <;> trivial
    · intro; trivial
  all_goals exact ⟨rfl, fun _ => trivial⟩

/-- Local preconditions of a forced effect, e.g. a choice still has a
    legal target. Ordinary phases and passing require no such hypothesis. -/
def PendingReady (cfg : Config) (s : GameState) : Prop :=
  match s.control with
  | .choose .. | .resolving .. | .combat .. => (s.actions cfg (fallback cfg s)).Premises
  | _ => True

theorem pending_ready {cfg : Config} {s : GameState} (wf : WellFormed cfg s) :
    PendingReady cfg s := by
  unfold PendingReady
  cases h : s.control with
  | choose p request => exact choice_premises wf h
  | combat a =>
    unfold GameState.actions fallback
    rw [h]
    apply (Edit.resolve_premises wf.1 (Edit.begin cfg s.board) a).bind
    intro; trivial
  | resolving a q =>
    unfold GameState.actions fallback
    rw [h]
    apply (Edit.resolveSupport_premises wf.1 (Edit.begin cfg s.board) s.turn a q).bind
    rintro ⟨f, next⟩
    dsimp only
    split
    · split <;> trivial
    · trivial
  | _ => trivial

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

theorem progress_of_ready {cfg : Config} {s : GameState} (live : Playing s)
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

theorem progress {cfg : Config} {s : GameState} (wf : WellFormed cfg s)
    (live : Playing s) (covered : Covered cfg s (fallback cfg s)) :
    ∃ t, Step cfg s (fallback cfg s) t :=
  progress_of_ready live (pending_ready wf) covered

theorem reachable_progress {cfg : Config} {s : GameState} (start : Reachable cfg s)
    (live : Playing s) (covered : Covered cfg s (fallback cfg s)) :
    ∃ i t, Step cfg s i t ∧ WellFormed cfg t := by
  obtain ⟨t, h⟩ := progress (reachable_wf start) live covered
  exact ⟨_, t, h, step_preserves (reachable_wf start) h⟩

/-- Coverage for the particular inputs of this strategy suffices.
    There is no totality assumption about unrelated commands. -/
def CoversStrategy (cfg : Config) : Prop :=
  ∀ s, Reachable cfg s → Playing s → Covered cfg s (fallback cfg s)

theorem game_progress {cfg : Config} (coverage : CoversStrategy cfg)
    {s : GameState} (start : Reachable cfg s) (live : Playing s) :
    ∃ i t, Step cfg s i t ∧ WellFormed cfg t :=
  reachable_progress start live (coverage s start live)

end NarutoCard
