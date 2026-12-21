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

private def response : Window :=
  { window with passed := true, pending :=
      [⟨1, { reply with card := id1 8 }, [], [], false⟩, ⟨0, reply, [], [], false⟩] }
private def unknown := { mainState with control := Control.window response }

example : ¬ Covered demo unknown (fallback demo unknown) := by
  intro h
  exact h rfl

end NarutoCard.Fixture
