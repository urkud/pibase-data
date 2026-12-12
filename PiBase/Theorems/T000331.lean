module

public import Mathlib
public import PiBase.Properties.LocallyMetrizableSpace
public import PiBase.Properties.LocallyPseudoMetrizableSpace

/-!
# T000331: Locally pseudometrizable ∧ $T_0$ ⇒ Locally metrizable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally pseudometrizable ∧ $T_0$ ⇒ Locally metrizable -/
@[pibase topology T000331]
theorem locallyMetrizableSpace_of_locallyPseudoMetrizableSpace_of_t0Space (X : Type*)
    [TopologicalSpace X] [LocallyPseudoMetrizableSpace X] [T0Space X] :
    LocallyMetrizableSpace X := by
  exact ⟨fun x ↦ (LocallyPseudoMetrizableSpace.exists_nhds x).imp fun U ⟨hU, h⟩ ↦
    ⟨hU, inferInstance⟩⟩

end PiBase
