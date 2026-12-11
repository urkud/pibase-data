module

public import Mathlib

/-!
# T000184: Fréchet Urysohn ⇒ Sequential
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Fréchet Urysohn ⇒ Sequential -/
@[pibase topology T000184]
theorem sequentialSpace_of_frechetUrysohnSpace (X : Type*) [TopologicalSpace X]
    [FrechetUrysohnSpace X] :
    SequentialSpace X :=
  inferInstance

end PiBase
