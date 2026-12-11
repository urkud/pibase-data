module

public import PiBase.Properties.Common
public import PiBase.Properties.PresimplyConnectedSpace

/-!
# Weakly locally simply connected (P000231)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every point has a simply connected neighborhood. -/
@[pibase topology P000231]
class WeaklyLocallySimplyConnectedSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_nhds : ∀ x : X, ∃ U ∈ 𝓝 x, PresimplyConnectedSpace U

end PiBase
