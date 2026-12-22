module

public import Table.View

public section
namespace Table
open NarutoCard
open Lean (Json toJson)

-- Only reveal search hits, never their positions in the deck.
def hits (g : GameState) (p : Seat) : List (Zone × CardId) :=
  let find := fun z => ((g.board p).zones z).filterMap fun c =>
    let d := Practice.cfg.card c
    let matchesReq := match g.control with
      | .choose who (.named n) => who == p && d.bind CardDef.printedName == some n
      | .choose who (.twin src) => who == p && Practice.number src == Practice.number c
      | _ => false
    if matchesReq then some (z,c) else none
  (find .deck ++ find .trash).mergeSort (fun a b => decide (a.2.serial ≤ b.2.serial))

def choice (g : GameState) (p : Seat) : Json := Id.run do
  let .choose who req := g.control | return .null
  if who != p then return .null
  let tag := match req with
    | .inspect _ => "inspect" | .hand .top => "top" | .hand .exile => "exile"
    | .twin _ | .named _ => "search"
    | .block _ | .conditionalBlock _ => "block"
  let top := if tag == "inspect" then ((g.board p).zones .deck).head?.map Practice.number else none
  let options := (hits g p).zipIdx.map fun ((z,c),i) =>
    Json.mkObj [("number", .str (Practice.number c)), ("index", toJson i), ("deck", toJson (z == Zone.deck))]
  return Json.mkObj [("kind", .str tag), ("top", toJson top), ("options", toJson options)]

def ref (t : TableState) (p : Seat) (key : String) : Option CardId := do
  let g := t.game
  if key == "L" then return (Practice.cfg.roster p).leader
  if key == "xL" then return (Practice.cfg.roster p.other).leader
  if key.startsWith "xF" then
    let i ← (key.drop 2).toString.toNat?
    return ← ((g.board p.other).zones .field)[i]?
  let i ← (key.drop 1).toString.toNat?
  match key.toList.head? with
  | some 'H' => ((g.board p).zones .hand)[i]?
  | some 'F' => ((g.board p).zones .field)[i]?
  | some 'S' => (t.rows p)[i]?.join
  | _ => none

structure Move where
  kind : String
  source : String := ""
  cost : List Nat := []
  targets : List String := []
  slot : Option Nat := none
  index : Option Nat := none
  windowStart : Option Nat := none
  deriving Lean.FromJson

def action (t : TableState) (p : Seat) (m : Move) : Option Action := do
  let src := ref t p m.source
  let ts ← m.targets.mapM (ref t p)
  let pay ← m.cost.mapM fun i => (Practice.cfg.roster p).chakra[i]?
  match m.kind with
  | "end" => return .endMain
  | "pass" => return .pass
  | "recharge" => return .recharge
  | "summon" => return .summon (← src)
  | "set" => return .set (← src)
  | "support" =>
    if m.index.isSome then guard (t.windowStart.isSome && m.windowStart == t.windowStart)
    return .support ⟨← src, pay, ts, m.index⟩
  | "main" =>
    guard (ts.length ≤ 1)
    return .main 0 pay ts.head?
  | "attack" =>
    let [dst] := ts | none
    return .attack (← src) dst
  | "ex" =>
    match ts with
    | [a] => return .singleEX (← src) a
    | [a,b] => return .ex (← src) a b
    | _ => none
  | "card" => return .answer (.card (← src))
  | "skip" => return .answer .skip
  | "bottom" | "top" => return .answer (.place (m.kind == "bottom"))
  | "search" =>
    let (z, c) ← (hits t.game p)[← m.index]?
    return .answer (.search z c none)
  | _ => none

def play (t : TableState) (cmd : Json) : Option (Input × Option Nat) := do
  let who ← (cmd.getObjValAs? Nat "seat").toOption
  guard (who < 2)
  let p := if who == 0 then Seat.first else Seat.second
  guard (t.game.control.player t.game.turn == some p)
  let m ← (cmd.getObjValAs? Move "action").toOption
  guard (m.cost.length ≤ 5 && m.targets.length ≤ 2 && m.slot.all (· < 5))
  return (.play p (← action t p m), m.slot)

structure Order where
  initial : List Nat
  redraw : Option (List Nat) := none
  deriving Lean.FromJson

def deal (p : Seat) (o : Order) : Deal :=
  let convert := fun xs => List.map (fun n => CardId.mk p (7 + n)) xs
  ⟨convert o.initial, o.redraw.map convert⟩

def opening (cmd : Json) : Option Setup := do
  let starter ← (cmd.getObjValAs? Nat "starter").toOption
  guard (starter < 2)
  let a ← (cmd.getObjValAs? Order "first").toOption
  let b ← (cmd.getObjValAs? Order "second").toOption
  return ⟨if starter == 0 then .first else .second, fun p => deal p (if p == .first then a else b)⟩

end Table
