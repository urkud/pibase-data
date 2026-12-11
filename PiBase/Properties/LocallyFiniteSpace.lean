module

public import PiBase.Properties.Common

/-!
# Locally finite (P000094)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every point has a finite neighborhood. -/
@[pibase topology P000094]
class LocallyFiniteSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_finite : ∀ x : X, ∃ U ∈ 𝓝 x, U.Finite

end PiBase
