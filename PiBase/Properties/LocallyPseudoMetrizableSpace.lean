module

public import PiBase.Properties.Common

/-!
# Locally pseudometrizable (P000144)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Each point has a pseudometrizable neighborhood. -/
@[pibase topology P000144]
class LocallyPseudoMetrizableSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_nhds : ∀ x : X, ∃ U ∈ 𝓝 x, PseudoMetrizableSpace U

end PiBase
