module

public import Mathlib
public import PiBase.Properties.StoneSpace

/-!
# T000532: Stone space ⇒ Totally separated
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Stone space ⇒ Totally separated -/
@[pibase topology T000532]
theorem totallySeparatedSpace_of_stoneSpace (X : Type*) [TopologicalSpace X] [PiBase.StoneSpace X] :
    TotallySeparatedSpace X :=
  inferInstance

end PiBase
