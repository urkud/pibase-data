module

public import Mathlib
public import PiBase.Properties.LocallyPseudoMetrizableSpace

/-!
# T000326: Pseudometrizable ⇒ Locally pseudometrizable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Pseudometrizable ⇒ Locally pseudometrizable -/
@[pibase topology T000326]
theorem locallyPseudoMetrizableSpace_of_pseudoMetrizableSpace (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] :
    LocallyPseudoMetrizableSpace X := by
  exact ⟨fun x ↦ ⟨univ, univ_mem, inferInstance⟩⟩

end PiBase
