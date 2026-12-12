module

public import Mathlib
public import PiBase.Properties.LocallyMetrizableSpace
public import PiBase.Properties.LocallyPseudoMetrizableSpace

/-!
# T000327: Locally metrizable ⇒ Locally pseudometrizable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally metrizable ⇒ Locally pseudometrizable -/
@[pibase topology T000327]
theorem locallyPseudoMetrizableSpace_of_locallyMetrizableSpace (X : Type*) [TopologicalSpace X]
    [LocallyMetrizableSpace X] :
    LocallyPseudoMetrizableSpace X := by
  exact ⟨fun x ↦ (LocallyMetrizableSpace.exists_nhds x).imp fun U ⟨hU, h⟩ ↦ ⟨hU, inferInstance⟩⟩

end PiBase
