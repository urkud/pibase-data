module

public import PiBase.Properties.Common

/-!
# Weakly locally contractible (P000224)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every point has a contractible neighborhood. -/
@[pibase topology P000224]
class WeaklyLocallyContractibleSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_nhds : ∀ x : X, ∃ U ∈ 𝓝 x, ContractibleSpace U

end PiBase
