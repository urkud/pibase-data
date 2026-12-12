module

public import Mathlib
public import PiBase.Properties.LocallyHausdorffSpace
public import PiBase.Properties.LocallyOrderableSpace

/-!
# T000751: Locally orderable ⇒ Locally Hausdorff
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally orderable ⇒ Locally Hausdorff -/
@[pibase topology T000751]
theorem locallyHausdorffSpace_of_locallyOrderableSpace (X : Type*) [TopologicalSpace X]
    [LocallyOrderableSpace X] :
    LocallyHausdorffSpace X := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hU, hO⟩ := LocallyOrderableSpace.exists_nhds (X := X) x
  obtain ⟨_, _⟩ := OrderableSpace.exists_order (X := U)
  exact ⟨U, hU, inferInstance⟩

end PiBase
