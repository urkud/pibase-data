module

public import Mathlib

/-!
# T000282: Regular ⇒ $R_1$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Regular ⇒ $R_1$ -/
@[pibase topology T000282]
theorem r1Space_of_regularSpace (X : Type*) [TopologicalSpace X] [RegularSpace X] :
    R1Space X :=
  inferInstance

end PiBase
