import NarutoCard.Rules.Deck

namespace NarutoCard.Fixture

/-- Synthetic registrations, independent of unpublished deck lists. -/
def roster (n : Nat) (p : Seat) : Roster :=
  ⟨⟨p, 0⟩, ⟨p, 1⟩, (List.range 5).map (fun i => ⟨p, 2 + i⟩),
    (List.range n).map (fun i => ⟨p, 7 + i⟩)⟩

def key (c : CardId) : CardKey :=
  ⟨match c.serial with
    | 0 => "L"
    | 1 => "S"
    | n => if n < 7 then "C" else "T" ++ toString (n % 13), "test"⟩

def config (e : Edition) : Config where
  edition := e
  catalogVersion := "test"
  catalog n := some (match n with
    | "L" => { revision := "test", kind := .leader, colors := ["a"],
               life := some (if e == .demo then 15 else 20), offense := some ⟨1, 3⟩ }
    | "S" => { revision := "test", kind := .summon }
    | "C" => { revision := "test", kind := .chakra }
    | _ => { revision := "test", kind := .character, colors := ["a", "b"],
             hp := some 7, offense := some ⟨2, 3⟩ })
  key := key
  roster := roster e.deckSize

def demo := config .demo

#guard checkDeck demo .first
#guard checkDeck (config .retail) .second
#guard !checkDeck { demo with edition := .retail } .first
#guard !checkDeck { demo with key := fun c => if c.serial < 7 then key c else ⟨"X", "test"⟩ } .first
#guard !checkDeck { demo with key := fun c => { key c with revision := "old" } } .first
#guard !checkDeck { demo with roster := fun p => { roster 30 p with summon := ⟨p, 0⟩ } } .first
#guard !checkDeck { demo with roster := fun _ => roster 30 .second } .first
private def wrongColor (n : CardNo) : Option CardDef :=
  if n == "T0" then some { revision := "test", kind := .character, colors := ["b"] }
  else demo.catalog n
#guard !checkDeck { demo with catalog := wrongColor } .first

end NarutoCard.Fixture
