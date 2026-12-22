import Vir.Resources
import Lean.Data.Json

def publishSite (assets : Vir.Resources.ResourceSet) (dir : System.FilePath) : IO Unit := do
  let site ← IO.ofExcept <| (assets.forSite "vir").mapError reprStr
  for asset in site.files do
    let path := dir / asset.path
    IO.FS.createDirAll (path.parent.getD dir)
    IO.FS.writeBinFile path asset.bytes
  let some program := site.programManifests[0]? | throw <| IO.userError "missing program"
  let manifest := Lean.Json.mkObj [
    ("loader", .str site.runtimeModule), ("runtime", .str site.runtimeManifest),
    ("program", .str program)]
  IO.FS.writeFile (dir / "app.json") manifest.compress
