module

public import Mathlib
public import PiBase.Properties.DevelopableSpace
public import PiBase.Properties.MooreSpace

/-!
# T000715: Moore space ⇒ Developable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Moore space ⇒ Developable -/
@[pibase topology T000715]
theorem developableSpace_of_mooreSpace (X : Type*) [TopologicalSpace X] [PiBase.MooreSpace X] :
    PiBase.DevelopableSpace X :=
  inferInstance

end PiBase
