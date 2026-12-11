module

public import Mathlib

/-!
# T000268: Pseudometrizable ⇒ Perfectly normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Pseudometrizable ⇒ Perfectly normal -/
@[pibase topology T000268]
theorem perfectlyNormalSpace_of_pseudoMetrizableSpace (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] :
    PerfectlyNormalSpace X :=
  inferInstance

end PiBase
