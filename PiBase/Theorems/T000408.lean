module

public import Mathlib
public import PiBase.Theorems.T000114
public import PiBase.Properties.FunctionallyHausdorffSpace
public import PiBase.Properties.SubmetrizableSpace

/-!
# T000408: Submetrizable ⇒ Functionally Hausdorff
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Submetrizable ⇒ Functionally Hausdorff -/
@[pibase topology T000408]
theorem functionallyHausdorffSpace_of_submetrizableSpace (X : Type*) [TopologicalSpace X]
    [SubmetrizableSpace X] :
    FunctionallyHausdorffSpace X := by
  rename_i tX _
  refine ⟨fun a b hab ↦ ?_⟩
  obtain ⟨t', ht, hm⟩ := SubmetrizableSpace.exists_coarser (X := X)
  have h := @functionallyHausdorffSpace_of_t35Space X t' (by let := t'; infer_instance)
  obtain ⟨f, hf⟩ := @FunctionallyHausdorffSpace.exists_continuousMap X t' h a b hab
  exact ⟨@ContinuousMap.mk X unitInterval tX _ f.toFun
    (continuous_le_dom ht (@ContinuousMap.continuous X _ t' _ f)), hf⟩

end PiBase
