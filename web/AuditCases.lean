import Audit
import AuditAssets
import Site
import NarutoCard.Tests.Boundaries

open NarutoCard Fixture.Paths

def main : IO Unit := do
  let dir : System.FilePath := "public/engine/audit"
  publishSite auditAssets dir
  let mut cases := #[]
  for x in paths do
    let .ok before := x.prior.run | throw <| IO.userError x.number
    let some (bad, reason) := variation x.prior.config before x.action | throw <| IO.userError x.number
    let rejected := { x.prior with inputs := x.prior.inputs ++ [bad] }
    for r in [x.whole, rejected] do
      let expected := Audit.run r
      unless expected.startsWith "[" do throw <| IO.userError expected
      if r.inputs == rejected.inputs && !expected.endsWith ("\"illegal:" ++ reason ++ "\"]") then
        throw <| IO.userError s!"rejection: {x.number}"
      cases := cases.push (x.number, (Lean.toJson (Audit.sample r)).compress, expected)
  IO.FS.writeFile (dir / "cases.json") (Lean.toJson cases).compress
  IO.println s!"{cases.size} native traces"
