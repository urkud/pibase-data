module

public import Mathlib
public import PiBase.Properties.FullyNormalSpace
public import PiBase.Properties.FullyT4Space

/-!
# T000337: Fully $T_4$ ⇒ Fully normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Fully $T_4$ ⇒ Fully normal -/
@[pibase topology T000337]
theorem fullyNormalSpace_of_fullyT4Space (X : Type*) [TopologicalSpace X] [PiBase.FullyT4Space X] :
    PiBase.FullyNormalSpace X :=
  inferInstance

end PiBase
