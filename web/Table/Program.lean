module
meta import Vir.Attributes
public import NarutoCard.Cards.Practice
public import NarutoCard.Game.Replay

public section
open NarutoCard

namespace Table

initialize current : IO.Ref (Option GameState) ← IO.mkRef none

@[vir_export]
def submit (cmd : String) : IO String := do
  let old ← current.get
  if cmd == "close" then
    current.set none
    return "closed"
  let next := match cmd, old with
    | "open", _ => init Practice.cfg Practice.ordered
    | "auto", some s => step Practice.cfg s .auto
    | _, _ => .illegal "command"
  match next with
  | .ok s =>
    current.set (some s)
    return s!"{(s.board .first).info.life}:{((s.board .first).zones .hand).length}:{(s.board .second).info.life}"
  | .illegal r => return "illegal:" ++ r
  | .unsupported r => return "unsupported:" ++ r
  | .unresolved r => return "unresolved:" ++ r

end Table
