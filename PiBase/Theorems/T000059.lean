module

public import Mathlib

/-!
# T000059: Sequential ⇒ $k_2$-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Sequential ⇒ $k_2$-space -/
@[pibase topology T000059]
theorem compactlyGeneratedSpace_of_sequentialSpace (X : Type*) [TopologicalSpace X]
    [SequentialSpace X] :
    CompactlyGeneratedSpace X :=
  inferInstance

end PiBase
