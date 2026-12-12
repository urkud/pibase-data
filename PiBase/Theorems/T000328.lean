module

public import Mathlib
public import PiBase.Properties.LocallyHausdorffSpace
public import PiBase.Properties.LocallyMetrizableSpace

/-!
# T000328: Locally metrizable ⇒ Locally Hausdorff
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally metrizable ⇒ Locally Hausdorff -/
@[pibase topology T000328]
theorem locallyHausdorffSpace_of_locallyMetrizableSpace (X : Type*) [TopologicalSpace X]
    [LocallyMetrizableSpace X] :
    LocallyHausdorffSpace X := by
  exact ⟨fun x ↦ (LocallyMetrizableSpace.exists_nhds x).imp fun U ⟨hU, h⟩ ↦
    ⟨hU, letI := TopologicalSpace.metrizableSpaceMetric U; inferInstance⟩⟩

end PiBase
