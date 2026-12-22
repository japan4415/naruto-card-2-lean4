module
meta import Vir.Attributes
public import Table.Scene
public import Table.Actions

public section
open NarutoCard
open Lean (Json toJson)

namespace Table

initialize current : IO.Ref (Option TableState) ← IO.mkRef none

def failure (kind msg : String) : String :=
  (Json.mkObj [("error", .str kind), ("message", .str msg)]).compress

def commit (t : TableState) (events : List Event := []) : IO String := do
  let frame := fun p => (view t p events).setObjVal! "choice" (choice t.game p)
  let result := Json.mkObj [("views", .arr #[frame .first, frame .second])]
  current.set (some t)
  return result.compress

def result {α : Type} (o : Outcome α) (ok : α → IO String) : IO String :=
  match o with
  | .ok v => ok v
  | .illegal r => pure (failure "illegal" r)
  | .unsupported r => pure (failure "unsupported" r)
  | .unresolved q => pure (failure "unresolved" q)

@[vir_export]
def submit (cmd : String) : IO String := do
  match cmd with
  | "close" =>
    current.set none
    return "closed"
  | "scene" => result (scene 7) fun t => commit t
  | "open" => result (init Practice.cfg Practice.ordered) fun g => commit { game := g }
  | "auto" =>
    let some t ← current.get | return failure "illegal" "closed"
    result (stepWithEvents Practice.cfg t.game .auto) fun (g, events) =>
      commit (advance t g none) events
  | _ =>
    let .ok json := Json.parse cmd | return failure "illegal" "command"
    if let some setup := opening json then
      return ← result (init Practice.cfg setup) fun g => commit { game := g }
    let some t ← current.get | return failure "illegal" "closed"
    let some (input, pos) := play t json | return failure "illegal" "input"
    result (stepWithEvents Practice.cfg t.game input) fun (g, events) =>
      commit (advance t g pos) events

end Table
