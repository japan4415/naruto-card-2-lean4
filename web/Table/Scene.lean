module
public import Table.View

public section
namespace Table
open NarutoCard

/-- First fifteen inputs of the deterministic practice scene in the design. -/
def scene (hidden : Nat := 7) : Outcome TableState := Id.run do
  let a := CardId.mk Seat.first
  let b := CardId.mk Seat.second
  let inputs : List Input := [
    .auto, .auto, .play .first .endMain, .auto, .auto, .auto,
    .play .second (.set (b hidden)), .play .second .endMain, .auto, .auto, .auto,
    .play .first (.summon (a 7)), .play .first (.main 0 [a 2] (some (a 7))),
    .play .first (.attack (a 7) (b 0)), .auto]
  let someStart := init Practice.cfg Practice.ordered
  let .ok g := someStart | return .unsupported "practice setup"
  let mut t : TableState := { game := g }
  for i in inputs do
    match stepWithEvents Practice.cfg t.game i with
    | .ok (s, _) => t := advance t s none
    | .illegal r => return .illegal r
    | .unresolved q => return .unresolved q
    | .unsupported r => return .unsupported r
  return .ok t

end Table
