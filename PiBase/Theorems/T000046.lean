module

public import Mathlib

/-!
# T000046: Totally separated ⇒ Totally disconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Totally separated ⇒ Totally disconnected -/
@[pibase topology T000046]
theorem totallyDisconnectedSpace_of_totallySeparatedSpace (X : Type*) [TopologicalSpace X]
    [TotallySeparatedSpace X] :
    TotallyDisconnectedSpace X :=
  inferInstance

end PiBase
