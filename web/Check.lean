import Table.Program
import Lean.Data.Json

open Table NarutoCard

#guard match scene 7, scene 10 with
  | .ok a, .ok b =>
    a.seq == 15 && a.windowStart == some 15 && a.game.control.player a.game.turn == some .second &&
    (view a .first).compress == (view b .first).compress &&
    (view a .second).compress != (view b .second).compress &&
    (hints a .first).compress == "{}" &&
    (hints a .second).compress.contains "\"S0\":{\"issue\":\"\"" &&
    (hints a .second).compress.contains "相手の手番には伏せた札" &&
    !(view a .first).compress.contains "N-018" && (view a .second).compress.contains "N-018" &&
    !(view a .first).compress.contains "香燐" && (view a .second).compress.contains "香燐" &&
    (view a .first).compress.contains "\"attributes\":[\"火\",\"雷\"]" &&
    (view a .first).compress.contains "\"traits\":[\"うちは一族\",\"鷹\"]"
  | _, _ => false

#guard
  let a := CardId.mk Seat.first 8
  let b := CardId.mk Seat.first 10
  let row := syncRow (List.replicate 5 none) [a] (some 3)
  let both := syncRow row [b, a] (some 3)
  syncRow both [a] none == row && both[0]? == some (some b) && both[3]? == some (some a)

#guard
  let cs := (List.range 9).map (fun i => CardId.mk Seat.first (i+7))
  let row := syncFront [] cs
  let after := syncFront row (cs.drop 1)
  row.length == 9 && after.head? == some none && after.drop 1 == row.drop 1 &&
    syncFront after cs.reverse == row

/-- Publish native results alongside the local test page, never a running match. -/
def main : IO Unit := do
  let mut cases := #[]
  let commands : List (String × String) := [
    ("open", "views"),
    ("auto", "views"),
    ("auto", "views"),
    ("auto", "illegal"),
    (r#"{"seat":1,"action":{"kind":"end","source":"","targets":[],"cost":[]}}"#, "illegal"),
    (r#"{"seat":0,"action":{"kind":"summon","source":"H999","targets":[],"cost":[]}}"#, "illegal"),
    ("scene", "views"),
    (r#"{"seat":1,"action":{"kind":"support","source":"S0","targets":[],"cost":[9]}}"#, "illegal"),
    (r#"{"seat":1,"action":{"kind":"support","source":"S0","targets":[],"cost":[0]}}"#, "views"),
    (r#"{"seat":0,"action":{"kind":"pass","source":"","targets":[],"cost":[]}}"#, "views"),
    (r#"{"seat":1,"action":{"kind":"pass","source":"","targets":[],"cost":[]}}"#, "views"),
    ("auto", "views"),
    ("auto", "views"),
    ("scene", "views"),
    (r#"{"seat":1,"action":{"kind":"pass","source":"","targets":[],"cost":[]}}"#, "views"),
    (r#"{"seat":0,"action":{"kind":"pass","source":"","targets":[],"cost":[]}}"#, "views"),
    ("auto", "views"),
    ("open", "views"),
    ("auto", "views"),
    ("auto", "views"),
    (r#"{"seat":0,"action":{"kind":"end","source":"","targets":[],"cost":[]}}"#, "views"),
    ("auto", "views"),
    ("auto", "views"),
    ("auto", "views"),
    (r#"{"seat":1,"action":{"kind":"main","source":"","targets":[],"cost":[]}}"#, "views"),
    (r#"{"seat":1,"action":{"kind":"card","source":"H0","targets":[],"cost":[]}}"#, "views"),
    (r#"{"seat":1,"action":{"kind":"set","source":"H2","targets":[],"cost":[],"slot":3}}"#, "views"),
    (r#"{"starter":1,"first":{"initial":[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29],"redraw":[29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0]},"second":{"initial":[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29]}}"#, "views"),
    ("auto", "views"),
    ("auto", "views"),
    (r#"{"seat":1,"action":{"kind":"end","source":"","targets":[],"cost":[]}}"#, "views"),
    ("scene", "views"),
    (r#"{"seat":1,"action":{"kind":"support","source":"S0","targets":[],"cost":[0]}}"#, "views"),
    (r#"{"seat":0,"action":{"kind":"support","source":"H0","targets":[],"cost":[1],"index":0}}"#, "illegal"),
    (r#"{"seat":0,"action":{"kind":"support","source":"H0","targets":[],"cost":[1],"index":0,"windowStart":14}}"#, "illegal"),
    (r#"{"seat":0,"action":{"kind":"support","source":"H0","targets":[],"cost":[1],"index":0,"windowStart":15}}"#, "views"),
    (r#"{"seat":1,"action":{"kind":"pass","source":"","targets":[],"cost":[]}}"#, "views"),
    (r#"{"seat":0,"action":{"kind":"pass","source":"","targets":[],"cost":[]}}"#, "unresolved"),
    (r#"{"seat":0,"action":{"kind":"support","source":"H2","targets":["F0"],"cost":[2]}}"#, "views"),
    ("close", "closed")]
  for (command, tag) in commands do
    let answer ← Table.submit command
    unless answer.contains tag do throw <| IO.userError s!"unexpected result for {command}"
    cases := cases.push (command, answer)
  let frames := fun (i : Nat) => do
    let (_, answer) ← cases[i]?
    let json ← (Lean.Json.parse answer).toOption
    (json.getObjValAs? (Array Lean.Json) "views").toOption
  let life := fun i => do
    let v ← (← frames i)[1]?
    ((← (v.getObjVal? "self").toOption).getObjValAs? Nat "life").toOption
  unless [8,11,12,16].map life == [some 17, some 19, some 17, some 15] do
    throw <| IO.userError "cut-in history"
  let some row := frames 26 | throw <| IO.userError "no support"
  unless !(row[0]!.compress.contains "N-018") && row[1]!.compress.contains "N-018" do
    throw <| IO.userError "private support"
  IO.FS.writeFile "public/engine/check.json" (Lean.toJson cases).compress
