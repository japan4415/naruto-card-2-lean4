import NarutoCard.Game.ReachableNumbering

namespace NarutoCard
variable {cfg : Config} {s : GameState} {w : Window}

theorem Reachable.main_support_iff (reach : Reachable cfg s) (phase : s.control = .phase .main)
    (r : Reply) :
    Covered cfg s (.play s.turn.actor (.support r)) ↔
      (Edit.begin cfg s.board).ResponseKnown s.turn ⟨none, s.turn.actor, false, []⟩ r := by
  have hb := (reachable_wf reach).1
  rw [← Edit.respond_covered_iff hb reach.demo]
  constructor
  · intro known
    have act := known.main_action phase
    simp only [Edit.mainAction, Bind.bind] at act
    exact act.left
  · intro known
    apply reach.main_covered phase
    · apply known.bind
      rintro ⟨_, _⟩ _; trivial
    · intro e c ok
      simp only [Edit.mainAction, Bind.bind, Plan.eval_bind_ok] at ok
      obtain ⟨⟨f, v⟩, response, eq⟩ := ok
      cases eq
      have facts := Edit.responded response
      obtain ⟨_, _, _, _, _, _, _, other, _⟩ := facts.payment
      exact ⟨other, facts.valid hb (by simp [Queue.Ready, Queue.ids]) (by simp [Window.Fresh])⟩

theorem window_response_action (cfg : Config) (phase : s.control = .window w) (r : Reply) :
    (s.actions cfg (.play w.priority (.support r))).eval =
      (((Edit.begin cfg s.board).respond s.turn w r).bind
        fun pair => .give (pair.1, Control.window pair.2)).eval := by
    simp [GameState.actions, phase, Edit.play, Control.player, Plan.need, Plan.bind,
      Plan.eval, Bind.bind, Pure.pure]

theorem Reachable.window_support_iff (reach : Reachable cfg s) (phase : s.control = .window w)
    (r : Reply) :
    Covered cfg s (.play w.priority (.support r)) ↔
      (Edit.begin cfg s.board).ResponseKnown s.turn w r := by
  have wf := reachable_wf reach
  rw [← Edit.respond_covered_iff wf.1 reach.demo]
  constructor
  · intro known
    have act := Plan.Covered.left known
    simp only [GameState.actions, phase, Edit.play, Plan.need, Control.player,
      Bind.bind, Plan.bind, Plan.Covered] at act
    exact (act trivial).left
  · intro known
    have act := window_response_action cfg phase r
    rw [Plan.eval_bind] at act
    rcases Plan.decides known with ⟨⟨e, v⟩, ok⟩ | ⟨_, bad⟩
    · rw [ok] at act
      have before : (Control.window w).valid cfg s.turn s.board = true := phase ▸ wf.2
      have numbers : w.Numbered := by
        have seq := reach.numbered
        rw [phase] at seq
        exact seq
      have facts := Edit.responded ok
      have valid := facts.valid wf.1 (Window.ready before) numbers.fresh
      obtain ⟨_, _, _, _, _, _, _, other, _⟩ := facts.payment
      apply covered_with_survivor (e := e) (c := .window v) (p := w.priority.other) reach.demo act
      · rw [defeated, exhausted, other]
        exact (reach.live (by rw [phase]; rfl)).survives w.priority.other
      · simpa [GameState.afterTurn, phase] using valid
    · exact (reject_action_iff.mpr (by rw [act, bad])).covered

end NarutoCard
