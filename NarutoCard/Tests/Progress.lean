import NarutoCard.Game.Progress
import NarutoCard.Tests.Step

namespace NarutoCard.Fixture

example : Covered demo mainState (fallback demo mainState) := by
  intro _
  trivial

example : ∃ t, Step demo mainState (fallback demo mainState) t := by
  apply progress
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

private def response : Window :=
  { window with passed := true, pending :=
      [⟨1, { reply with card := id1 8 }, [], [], false⟩, ⟨0, reply, [], [], false⟩] }
private def unknown := { mainState with control := Control.window response }

example : ¬ Covered demo unknown (fallback demo unknown) := by
  intro h
  exact h rfl

end NarutoCard.Fixture
