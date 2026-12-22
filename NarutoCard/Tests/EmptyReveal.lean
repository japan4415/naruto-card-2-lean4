import NarutoCard.Game.ChoiceProgress
import NarutoCard.Tests.InitialPaths

namespace NarutoCard.Fixture.Paths

/-- Leave N-013 last. On turn 24, N-022 puts it onto the field.
    Delaying the loss check is a hypothesis, not a ruling. -/
def lastEntry (timing : Option Bool) : Record :=
  let start := order .first ((demo.roster .second).deck.erase (id2 8))
  let round := turnEnd .first ++ turnEnd .second
  let inputs := beginMain ++ (List.replicate 11 round).flatten ++ turnEnd .first ++
    [.play .second (.summon (id2 7)), .play .second (.singleEX (id2 16) (id2 7))]
  ⟨{ Integrated.cfg with rulings := { loseDuringEffect := timing } }, start, inputs⟩

#guard (lastEntry none).inputs.length == 96
#guard (lastEntry none).config.key (id2 8) == ⟨"N-013", "demo-2026-12"⟩
#guard (lastEntry none).config.key (id2 16) == ⟨"N-022", "demo-2026-12"⟩

#guard match (lastEntry none).run with
  | .unresolved "empty before entry effect" => true
  | _ => false
#guard ok (lastEntry (some true)).run fun s => s.control == .won .first

private def delayed := lastEntry (some false)
private def pending (s : GameState) :=
  s.control == .choose .second (.conditionalBlock "うちは一族") &&
  s.turn.number == 24 && ((s.board .second).zones .deck).isEmpty &&
  (s.board .second).zones .field == [id2 8, id2 16]

#guard match ({ delayed with inputs := delayed.inputs ++
    [.play .second (.answer (.card (id1 0)))] } : Record).run with
  | .unresolved "empty deck on reveal" => true
  | _ => false

set_option maxHeartbeats 15000000 in
private theorem reached : ok delayed.run pending = true := by decide +kernel

theorem delayed_entry_stalls :
    ∃ s, (lastEntry (some false)).run = .ok s ∧ Reachable (lastEntry (some false)).config s ∧
      Playing s ∧ ∀ i u, ¬ Step (lastEntry (some false)).config s i u := by
  have checked := reached
  cases result : delayed.run with
  | ok s =>
    have reach := Record.reachable result
    simp [result, ok, pending] at checked
    obtain ⟨⟨⟨phase, _⟩, empty⟩, _⟩ := checked
    refine ⟨s, result, reach, fun p => by simp [phase], ?_⟩
    intro i u st
    exact (reach.any_choice_step_iff phase).mp ⟨i, u, st⟩ empty
  | _ => simp [result, ok] at checked

end NarutoCard.Fixture.Paths
