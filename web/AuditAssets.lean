import Vir.Resources.Assets

def auditAssets : Vir.Resources.ResourceSet :=
  include_vir_assets (modules := #[Audit])
