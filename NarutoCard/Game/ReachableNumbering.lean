import NarutoCard.Game.WindowSerials

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board} {e f : Edit cfg b} {t : Turn} {ctrl : Control}

theorem entry_numbered (g : Edit cfg b) (p : Seat) (c : CardId) :
    (g.onEntry p c).Numbered := by unfold onEntry; split <;> trivial

theorem single_numbered {effect : SingleEntry}
    (ok : (e.singleEntry t effect).eval = .ok (f, ctrl)) : ctrl.Numbered := by
  cases effect with
  | named => cases ok; trivial
  | reveal =>
    obtain ⟨⟨_, _⟩, _, after⟩ := Plan.eval_bind_ok.mp ok
    dsimp only at after
    split at after
    · cases after; trivial
    · obtain ⟨_, _, last⟩ := Plan.eval_bind_ok.mp after
      split at last
      · obtain ⟨_, _, choice⟩ := Plan.eval_bind_ok.mp last
        split at choice <;> cases choice
        · trivial
        · exact entry_numbered ..
      · cases last; exact entry_numbered ..

theorem main_numbered {act : Action} (hb : Board.OK cfg b)
    (ok : (e.mainAction t act).eval = .ok (f, ctrl)) : ctrl.Numbered := by
  cases act <;> simp only [mainAction, Bind.bind, Plan.eval_bind_ok, Pure.pure,
    Plan.eval, Outcome.ok.injEq, Prod.mk.injEq, Plan.deny, ↓reduceDIte, reduceCtorEq] at ok
  case summon =>
    obtain ⟨_, _, _, rfl⟩ := ok
    exact entry_numbered ..
  case recharge | set | attack =>
    obtain ⟨_, _, _, rfl⟩ := ok
    trivial
  case support =>
    obtain ⟨⟨_, _⟩, response, _, rfl⟩ := ok
    exact (responded response).numbered rfl
  case endMain =>
    rw [← ok.2]; trivial
  case ex =>
    obtain ⟨_, _, _, rfl⟩ := playEX_other hb ok
    trivial
  case singleEX =>
    simp only [playSingle, Bind.bind, Plan.eval_bind_ok] at ok
    obtain ⟨_, _, _, _, ⟨_, _⟩, _, _, _, rest⟩ := ok
    split at rest <;> simp only [Plan.eval_bind_ok] at rest
    case' isTrue => obtain ⟨_, _, _, _, rest⟩ := rest
    all_goals
      obtain ⟨_, _, _, _, last⟩ := rest
      exact single_numbered last
  case main =>
    obtain ⟨⟨_, _⟩, _, next⟩ := Plan.eval_bind_ok.mp ok
    dsimp only at next
    split at next
    · obtain ⟨_, _, eq⟩ := Plan.eval_bind_ok.mp next
      cases eq; trivial
    · obtain ⟨_, _, draw⟩ := Plan.eval_bind_ok.mp next
      split at draw
      · obtain ⟨_, _, choice⟩ := Plan.eval_bind_ok.mp draw
        split at choice <;> cases choice <;> trivial
      · cases draw; trivial
    · obtain ⟨_, _, eq⟩ := Plan.eval_bind_ok.mp next
      cases eq; trivial
    · contradiction

theorem play_numbered {p : Seat} {c : Control} {act : Action}
    (hb : Board.OK cfg b) (prev : c.Numbered)
    (ok : (e.play t c p act).eval = .ok (f, ctrl)) : ctrl.Numbered := by
  obtain ⟨_, _, rest⟩ := Plan.eval_bind_ok.mp ok
  dsimp only at rest
  split at rest
  · exact main_numbered hb rest
  · next q _ _ _ =>
    obtain ⟨_, _, eq⟩ := Plan.eval_bind_ok.mp rest
    cases eq; exact q.next_numbered
  · obtain ⟨_, _, eq⟩ := Plan.eval_bind_ok.mp rest
    cases eq; trivial
  · obtain ⟨_, passed, eq⟩ := Plan.eval_bind_ok.mp rest
    cases eq; exact Window.pass_numbered prev passed
  · obtain ⟨⟨_, _⟩, responded', eq⟩ := Plan.eval_bind_ok.mp rest
    cases eq; exact (responded responded').numbered prev
  · contradiction

end NarutoCard.Edit

namespace NarutoCard
variable {cfg : Config} {s u : GameState} {i : Input}

theorem Control.Numbered.conclude_ok {b : Board} {c d : Control} (h : c.Numbered)
    (ok : (conclude cfg b c).eval = .ok d) : d.Numbered := by
  have finish : (adjudicate cfg.edition b c).eval = .ok d → d.Numbered := by
    unfold adjudicate
    split
    · intro bad; contradiction
    · split <;> intro done <;> cases done <;> first | exact h | trivial
  cases c <;> first | exact finish ok | cases ok <;> trivial

theorem Step.numbered (st : Step cfg s i u) (wf : WellFormed cfg s)
    (prev : s.control.Numbered) : u.control.Numbered := by
  obtain ⟨e, c, ok, _, _, done⟩ := st.action_result
  have next : c.Numbered := by
    simp only [GameState.actions] at ok
    split at ok
    · contradiction
    · exact Edit.automatic_numbered ok
    · exact Edit.play_numbered wf.1 prev ok
  exact next.conclude_ok done

theorem Reachable.numbered (reach : Reachable cfg s) : s.control.Numbered := by
  obtain ⟨_, _, _, start, path⟩ := reach
  have result := run_preserves (inv := fun v => WellFormed cfg v ∧ v.control.Numbered)
    (fun ⟨wf, before⟩ step => ⟨step_preserves wf step, step.numbered wf before⟩)
    path ⟨init_wf (init_spec.mpr start), by
      obtain ⟨_, _, _, _, phase, _⟩ := start
      rw [phase]; trivial⟩
  exact result.2

end NarutoCard
