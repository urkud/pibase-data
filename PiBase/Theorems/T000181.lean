module

public import Mathlib
public import PiBase.Properties.LocallyMetrizableSpace

/-!
# T000181: Metrizable ⇒ Locally metrizable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Metrizable ⇒ Locally metrizable -/
@[pibase topology T000181]
theorem locallyMetrizableSpace_of_metrizableSpace (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] :
    LocallyMetrizableSpace X :=
  ⟨fun _ ↦ ⟨univ, univ_mem, inferInstance⟩⟩

end PiBase
