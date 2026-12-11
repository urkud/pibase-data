module

public import Mathlib

/-!
# T000325: $k_2$-space ⇒ $k_1$-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $k_2$-space ⇒ $k_1$-space -/
@[pibase topology T000325]
theorem compactlyCoherentSpace_of_compactlyGeneratedSpace (X : Type*) [TopologicalSpace X]
    [CompactlyGeneratedSpace X] :
    CompactlyCoherentSpace X :=
  inferInstance

end PiBase
