import Lake
open Lake DSL

package tabletop where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`warningAsError, true⟩]

require «naruto-card-2-lean4» from ".."
require lean_vir from git "https://github.com/leanprover/lean-vir.git" @
  "64497b98aaa39378bc581f2f1e87c4412e2d4154" -- v4.36.0

lean_lib Table
lean_lib Site

lean_lib Audit
lean_lib AuditAssets where
  needs := #[`+Audit:virResourcePack]

lean_lib Assets where
  needs := #[`+Table.Program:virResourcePack]

@[default_target]
lean_exe publish where
  root := `Main
