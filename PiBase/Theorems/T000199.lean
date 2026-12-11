module

public import Mathlib

/-!
# T000199: Polish ⇒ Separable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Polish ⇒ Separable -/
@[pibase topology T000199]
theorem separableSpace_of_polishSpace (X : Type*) [TopologicalSpace X] [PolishSpace X] :
    TopologicalSpace.SeparableSpace X :=
  inferInstance

end PiBase
