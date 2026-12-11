module

public import PiBase.Properties.Common
public import PiBase.Properties.OrderableSpace

/-!
# Locally orderable (P000120)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Each point has an orderable neighborhood. -/
@[pibase topology P000120]
class LocallyOrderableSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_nhds : ∀ x : X, ∃ U ∈ 𝓝 x, OrderableSpace U

end PiBase
