import NarutoCard.Game.Progress
import NarutoCard.Tests.Step

namespace NarutoCard.Fixture

example : Covered demo mainState (fallback demo mainState) := by
  intro _
  trivial

example : ∃ t, Step demo mainState (fallback demo mainState) t := by
  apply progress_of_ready
  · intro p; simp [mainState]
  · trivial
  · intro _; trivial

private def chooseOne := { mainState with control := Control.choose .first (.hand .top) }

example : PendingReady demo chooseOne := by
  exact ⟨rfl, fun _ => ⟨by decide, fun _ => ⟨by decide, fun _ => trivial⟩⟩⟩

example : Covered demo chooseOne (fallback demo chooseOne) := by
  intro _ _ _
  trivial

example (dst : Destination) (s : GameState) (h : Reachable demo s)
    (choice : s.control = .choose .first (.hand dst)) :
    (s.board .first).zones .hand ≠ [] :=
  (reachable_wf h).choice_nonempty choice

example {cfg : Config} {s : GameState} (h : Reachable cfg s) {p : Seat} {r : Request}
    (choice : s.control = .choose p r) {reason : String} :
    ¬ (s.actions cfg (fallback cfg s)).Rejects reason :=
  (choice_premises (reachable_wf h) choice).no_reject

private def emptyAt (k : Zone) : Board :=
  board.set .first { board .first with zones := (board .first).zones.put k [] }

#guard !chooseOne.control.aligned third (emptyAt .hand)
#guard !(Control.choose .first (.inspect ⟨none, []⟩)).aligned third (emptyAt .deck)

private def unknownTarget := { attack with target := ⟨id2 99, 0⟩ }
private def badCost : Activation :=
  ⟨0, { reply with cost := [id2 99] }, [], [.deploy], false⟩

#guard (Control.combat unknownTarget).aligned third board
#guard !(Control.combat unknownTarget).valid demo third board
#guard !(Control.choose .first (.twin (id1 99))).valid demo third board
#guard !(Control.window { window with pending := [badCost] }).valid demo third board
#guard !(Control.choose .second (.inspect ⟨some unknownTarget, []⟩)).valid demo third board
#guard !(Control.resolving badCost ⟨none, []⟩).valid demo third board

-- Registration alone does not make a departed target eligible for damage.
private def departed := { attack with target := ⟨id2 8, 0⟩ }
#guard (Control.combat departed).valid demo third board
#guard match (edit.resolve departed).eval with
  | .unresolved "combatant departed" => true
  | _ => false

private def pending : Activation := ⟨0, reply, [], [.deploy, .stop], false⟩

private def reserved (cards spent : List CardId) : Board :=
  let s := board .second
  let zones := cards.foldl (fun z c => z.transfer .hand .support c) s.zones
  board.set .second { s with zones, chakra := { s.chakra with spent } }

private def checkRecord (a : Activation) (b := reserved [id2 7] [id2 2]) :=
  let cfg := install demo (id2 7) "N-008" Cards.n008
  (Control.window { window with pending := [a] }).valid cfg third b

#guard checkRecord pending
#guard !checkRecord pending (reserved [] [id2 2])
#guard !checkRecord pending (reserved [id2 7] [])
#guard !checkRecord pending (reserved [id2 7] [id2 3])
#guard !checkRecord { pending with ops := [.heal 10] }
#guard !checkRecord { pending with reply := { reply with cost := [id1 2] } }
#guard !checkRecord { pending with reply := { reply with cost := [] } }
#guard !checkRecord { pending with
    reply := { reply with targets := [id1 7] },
    refs := [⟨id1 7, 1⟩] }
#guard !checkRecord { pending with refs := [⟨id1 7, 1⟩] }

private def pairValid (card cost : CardId) :=
  let cfg := install (install demo (id2 7) "N-008" Cards.n008) (id2 8) "N-008" Cards.n008
  let second := { pending with serial := 1, reply := { reply with card, cost := [cost] } }
  (Control.window { window with pending := [second, pending] }).valid cfg third
    (reserved [id2 7, id2 8] [id2 2, id2 3])

#guard pairValid (id2 8) (id2 3)
#guard !pairValid (id2 7) (id2 3)
#guard !pairValid (id2 8) (id2 2)

private def response : Window :=
  { window with passed := true, pending :=
      [⟨1, { reply with card := id1 8 }, [], [], false⟩, ⟨0, reply, [], [], false⟩] }
private def unknown := { mainState with control := Control.window response }

example : ¬ Covered demo unknown (fallback demo unknown) := by
  intro h
  exact h rfl

-- Exercise the public progress theorem without assuming PendingReady.
theorem demo_progress : ∃ s i t, Init demo setup s ∧ Step demo s i t ∧ WellFormed demo t := by
  let s : GameState := ⟨board, ⟨.first, 0⟩, .phase .refresh⟩
  have start : Init demo setup s := init_spec.mp rfl
  have reach : Reachable demo s := ⟨setup, s, [], start, .nil _⟩
  have live : Playing s := by intro p; simp [s]
  have covered : Covered demo s (fallback demo s) := by trivial
  obtain ⟨i, t, st, wf⟩ := reachable_progress reach live covered
  exact ⟨s, i, t, start, st, wf⟩

end NarutoCard.Fixture
