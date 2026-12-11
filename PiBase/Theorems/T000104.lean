module

public import Mathlib
public import PiBase.Properties.FullyT4Space

/-!
# T000104: Fully $T_4$ ⇒ $T_1$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Fully $T_4$ ⇒ $T_1$ -/
@[pibase topology T000104]
theorem t1Space_of_fullyT4Space (X : Type*) [TopologicalSpace X] [PiBase.FullyT4Space X] :
    T1Space X :=
  inferInstance

end PiBase
