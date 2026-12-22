import Table.Program
import Lean.Data.Json

open Table NarutoCard

#guard match scene 7, scene 10 with
  | .ok a, .ok b =>
    a.seq == 15 && a.game.control.player a.game.turn == some .second &&
    (view a .first).compress == (view b .first).compress &&
    (view a .second).compress != (view b .second).compress &&
    !(view a .first).compress.contains "N-018" && (view a .second).compress.contains "N-018"
  | _, _ => false

#guard
  let a := CardId.mk Seat.first 8
  let b := CardId.mk Seat.first 10
  let row := syncRow (List.replicate 5 none) [a] (some 3)
  let both := syncRow row [b, a] (some 3)
  syncRow both [a] none == row && both[0]? == some (some b) && both[3]? == some (some a)

/-- Publish native results alongside the local test page, never a running match. -/
def main : IO Unit := do
  let mut cases := #[]
  for command in ["open", "auto", "auto", "auto", "scene", "close"] do
    let answer ← Table.submit command
    cases := cases.push (command, answer)
  IO.FS.writeFile "public/engine/check.json" (Lean.toJson cases).compress
