module

public import Mathlib

/-!
# T000200: Polish ⇒ Completely metrizable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Polish ⇒ Completely metrizable -/
@[pibase topology T000200]
theorem isCompletelyMetrizableSpace_of_polishSpace (X : Type*) [TopologicalSpace X]
    [PolishSpace X] :
    TopologicalSpace.IsCompletelyMetrizableSpace X :=
  inferInstance

end PiBase
