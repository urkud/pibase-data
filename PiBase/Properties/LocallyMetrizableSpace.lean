module

public import PiBase.Properties.Common

/-!
# Locally metrizable (P000082)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Each point has a metrizable neighborhood. -/
@[pibase topology P000082]
class LocallyMetrizableSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_nhds : ∀ x : X, ∃ U ∈ 𝓝 x, MetrizableSpace U

end PiBase
