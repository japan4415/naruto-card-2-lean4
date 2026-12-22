import Vir.Resources.Assets

def assets : Vir.Resources.ResourceSet :=
  include_vir_assets (modules := #[Table.Program])
