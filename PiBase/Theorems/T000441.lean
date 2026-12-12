module

public import Mathlib
public import PiBase.Properties.CountablyTightSpace
public import PiBase.Properties.HereditarilySeparableSpace

/-!
# T000441: Hereditarily separable ⇒ Countably tight
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hereditarily separable ⇒ Countably tight -/
@[pibase topology T000441]
theorem countablyTightSpace_of_hereditarilySeparableSpace (X : Type*) [TopologicalSpace X]
    [HereditarilySeparableSpace X] :
    CountablyTightSpace X := by
  refine ⟨fun A p hp ↦ ?_⟩
  have := HereditarilySeparableSpace.separableSpace (X := X) A
  obtain ⟨D, hDc, hD⟩ := exists_countable_dense A
  refine ⟨(↑) '' D, Subtype.coe_image_subset _ _, hDc.image _, ?_⟩
  have hA : A ⊆ closure ((↑) '' D) := Subtype.dense_iff.1 hD
  exact closure_minimal hA isClosed_closure hp

end PiBase
