import Table.Program
import Lean.Data.Json

/-- Publish native results alongside the local test page, never a running match. -/
def main : IO Unit := do
  let mut cases := #[]
  for command in ["open", "auto", "auto", "auto", "close"] do
    let answer ← Table.submit command
    cases := cases.push (command, answer)
  IO.FS.writeFile "public/engine/check.json" (Lean.toJson cases).compress
