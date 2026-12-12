module

public import Mathlib
public import PiBase.Properties.KCSpace
public import PiBase.Properties.WeakHausdorffSpace

/-!
# T000227: KC ⇒ Weak Hausdorff
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- KC ⇒ Weak Hausdorff -/
@[pibase topology T000227]
theorem weakHausdorffSpace_of_kcSpace (X : Type*) [TopologicalSpace X] [KCSpace X] :
    WeakHausdorffSpace X := by
  exact ⟨fun K _ _ _ f ↦ KCSpace.isClosed_of_isCompact _ (isCompact_range f.continuous)⟩


end PiBase
