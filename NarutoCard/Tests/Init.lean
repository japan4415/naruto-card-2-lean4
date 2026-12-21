import NarutoCard.Tests.Deck
import NarutoCard.Rules.Init

namespace NarutoCard.Fixture

def setup : Setup := ⟨.first, fun p => ⟨(demo.roster p).deck, none⟩⟩

def opening (s : GameState) (p : Seat) :=
  let a := s.board p
  (a.info.life, (a.zones .hand).length, (a.zones .deck).length, a.chakra.available)

#guard match init demo setup with
  | .ok s => opening s .first == (15, 5, 25, 5) && opening s .second == (17, 5, 25, 5)
  | _ => false
#guard match init demo { setup with starter := .second } with
  | .ok s => opening s .first == (17, 5, 25, 5) && s.turn.actor == .second
  | _ => false
#guard match init (config .retail) setup with
  | .unresolved _ => true
  | _ => false
#guard match init demo { setup with deal := fun _ => ⟨[], none⟩ } with
  | .illegal _ => true
  | _ => false

private def gap : Config := { demo with
  catalog := fun n => if n == "T0" then none else demo.catalog n }
#guard match init gap setup with
  | .unsupported "missing catalog entry" => true
  | _ => false

private def wrongLeader : Config := { demo with
  roster := fun p => { demo.roster p with leader := ⟨p, 7⟩ } }
#guard match init wrongLeader setup with
  | .illegal "leader slot" => true
  | _ => false

end NarutoCard.Fixture
