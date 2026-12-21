import NarutoCard.Tests.Witness
import NarutoCard.Tests.Integrated

namespace NarutoCard.Fixture

/-- Reach a marked input from setup, then finish its effects in the same turn. -/
structure ExampleRun where
  number : CardNo
  prior : Record
  action : Input
  rest : List Input := []

namespace ExampleRun

/-- Replay the whole record for assertions about the resulting card effects. -/
def whole (x : ExampleRun) : Record :=
  { x.prior with inputs := x.prior.inputs ++ (x.action :: x.rest) }

def result (x : ExampleRun) := x.whole.run

def inDeck (d : CardDef) : CardDef :=
  if d.revision == "starter-preview" then { d with colors := ["a"] } else d

def uses (x : ExampleRun) (s : GameState) : Bool :=
  let cfg := x.prior.config
  let scene : Scenario := ⟨x.number, cfg, s, x.action⟩
  (Cards.lookup x.number).any fun d =>
    scene.sources.any fun c =>
      cfg.key c == ⟨x.number, d.revision⟩ && cfg.card c == some (inDeck d)

def check (x : ExampleRun) : Bool :=
  let cfg := x.prior.config
  match x.prior.run with
  | .ok s =>
    x.uses s && match step cfg s x.action with
      | .ok t => match replay cfg t x.rest with
        | .ok u => u.control == .phase .main && u.turn == s.turn
        | _ => false
      | _ => false
  | _ => false

def Valid (x : ExampleRun) : Prop :=
  let cfg := x.prior.config
  ∃ s t u, x.prior.run = .ok s ∧ Reachable cfg s ∧
    (∃ d, Cards.lookup x.number = some d ∧
      ∃ c ∈ (Scenario.mk x.number cfg s x.action).sources,
        cfg.key c = ⟨x.number, d.revision⟩ ∧ cfg.card c = some (inDeck d)) ∧
    Covered cfg s x.action ∧ Step cfg s x.action t ∧ Run (Step cfg) t x.rest u ∧
    u.control = .phase .main ∧ u.turn = s.turn ∧ Reachable cfg u ∧ WellFormed cfg u

theorem sound {x : ExampleRun} (h : x.check = true) : x.Valid := by
  unfold check at h
  split at h <;> try contradiction
  next s start =>
    obtain ⟨identity, done⟩ := Bool.and_eq_true _ _ |>.mp h
    split at done <;> try contradiction
    next t play =>
      split at done <;> try contradiction
      next u finish =>
        simp only [Bool.and_eq_true] at done
        have initial := Record.reachable start
        have st := step_sound play
        have run := replay_spec.mp finish
        have last := initial.run (.cons st run)
        refine ⟨s, t, u, start, initial, ?_, st.covered, st, run, eq_of_beq done.1,
          eq_of_beq done.2, last, reachable_wf last⟩
        unfold uses at identity
        cases card : Cards.lookup x.number with
        | none => simp [card] at identity
        | some d =>
          refine ⟨d, rfl, ?_⟩
          simpa only [card, Option.any, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] using identity

theorem Valid.complete_record {x : ExampleRun} (valid : x.Valid) :
    ∃ u, x.whole.run = .ok u ∧ u.control = .phase .main ∧ WellFormed x.whole.config u := by
  obtain ⟨s, t, u, prior, _, _, _, st, rest, main, _, _, wf⟩ := valid
  obtain ⟨start, init, before⟩ := record_spec.mp prior
  exact ⟨u, record_spec.mpr ⟨start, init, before.append (.cons st rest)⟩, main, wf⟩

theorem Valid.covered_inputs {x : ExampleRun} (valid : x.Valid) :
    x.whole.CoveredInputs := by
  obtain ⟨u, ok, _⟩ := valid.complete_record
  exact Record.covered_inputs ok

private def deploy : ExampleRun :=
  ⟨"N-007", ⟨Integrated.cfg, setup, [.auto, .auto]⟩, .play .first (.summon (id1 7)), []⟩

#guard deploy.check
#guard !({ deploy with number := "N-002" } : ExampleRun).check
#guard !({ deploy with prior := { deploy.prior with inputs := [.auto] } } : ExampleRun).check
#guard !({ deploy with rest := [.play .first .endMain] } : ExampleRun).check

-- Reaching a later main phase would hide an unrelated turn change.
#guard !({ deploy with rest := [.play .first .endMain, .auto, .auto, .auto] } : ExampleRun).check

end ExampleRun
end NarutoCard.Fixture
