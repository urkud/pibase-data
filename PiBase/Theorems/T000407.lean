module

public import Mathlib
public import PiBase.Properties.SubmetrizableSpace

/-!
# T000407: Metrizable ⇒ Submetrizable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Metrizable ⇒ Submetrizable -/
@[pibase topology T000407]
theorem submetrizableSpace_of_metrizableSpace (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] :
    SubmetrizableSpace X := by
  exact ⟨⟨_, le_rfl, inferInstance⟩⟩

end PiBase
