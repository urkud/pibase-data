module

public import Mathlib
public import PiBase.Properties.MooreSpace

/-!
# T000716: Moore space ⇒ $T_3$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Moore space ⇒ $T_3$ -/
@[pibase topology T000716]
theorem t3Space_of_mooreSpace (X : Type*) [TopologicalSpace X] [PiBase.MooreSpace X] :
    T3Space X :=
  inferInstance

end PiBase
