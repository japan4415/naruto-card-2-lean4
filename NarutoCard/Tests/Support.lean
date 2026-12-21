import NarutoCard.Cards.Support
import NarutoCard.Effects.Support
import NarutoCard.Tests.Power

namespace NarutoCard.Fixture
open Cards

def attack : Attack := ⟨⟨id1 0, 0⟩, ⟨id2 0, 0⟩, false, false⟩
def window : Window := { attack := some attack, priority := .second }
def support (n : CardNo) (d : CardDef) := Edit.begin (install demo (id2 7) n d) board
def reply : Reply := { card := id2 7, cost := [id2 2] }

#guard refused ((support "N-008" n008).respond third window reply)
#guard succeeds ((support "N-008" n008).setSupport .second (id2 7)) fun e =>
  (e.board .second).chakra.available == 5 &&
  refused (e.respond third { window with attack := none } reply) &&
  refused (e.respond third window { reply with cost := [] }) &&
  succeeds (e.respond third window reply) fun pair =>
    pair.2.priority == .first && pair.2.pending.length == 1 &&
    (pair.1.board .second).chakra.available == 4 &&
    refused (pair.1.respond third { pair.2 with priority := .second } { reply with cost := [id2 3] })

#guard refused (edit.move .first .hand .support (id1 7))

private def ownWindow : Window := { attack := none, priority := .first }
private def fromHand : Reply := { card := id1 7, cost := [] }
private def noAbility := Edit.begin (install demo (id1 7) "N-007" n007) board
private def unlisted := Edit.begin { demo with catalog := fun _ => none } board

private def wrongVersion := Edit.begin
  { demo with catalog := fun _ => some { n008 with revision := "wrong version" } } board

#guard match (wrongVersion.setSupport .first (id1 7)).eval,
    (wrongVersion.respond third ownWindow fromHand).eval with
  | .unsupported _, .unsupported _ => true
  | _, _ => false
#guard refused (noAbility.setSupport .first (id1 7))
#guard refused (noAbility.respond third ownWindow fromHand)
#guard match (unlisted.setSupport .first (id1 7)).eval,
    (unlisted.respond third ownWindow fromHand).eval with
  | .unsupported _, .unsupported _ => true
  | _, _ => false

private def many : Config := { demo with catalog := fun _ => some { n008 with revision := "test" } }

#guard succeeds ((Edit.begin many board).draw .first 1) fun e =>
  succeeds ([7, 8, 9, 10, 11].foldlM (fun f n => f.setSupport .first (id1 n)) e) fun f =>
    ((f.board .first).zones .support).length == 5 && refused (f.setSupport .first (id1 12))

end NarutoCard.Fixture
