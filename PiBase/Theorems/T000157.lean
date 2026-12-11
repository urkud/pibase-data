module

public import Mathlib
public import PiBase.Properties.DowkerSpace

/-!
# T000157: Dowker ⇒ $T_4$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Dowker ⇒ $T_4$ -/
@[pibase topology T000157]
theorem t4Space_of_dowkerSpace (X : Type*) [TopologicalSpace X] [PiBase.DowkerSpace X] :
    T4Space X :=
  inferInstance

end PiBase
