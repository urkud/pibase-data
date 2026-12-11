module

public import Mathlib
public import PiBase.Properties.InjectivelyPathConnectedSpace
public import PiBase.Properties.PrepathConnectedSpace

/-!
# T000039: Injectively path connected ⇒ Path connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Injectively path connected ⇒ Path connected -/
@[pibase topology T000039]
theorem prepathConnectedSpace_of_injectivelyPathConnectedSpace (X : Type*) [TopologicalSpace X]
    [InjectivelyPathConnectedSpace X] :
    PrepathConnectedSpace X := by
  refine ⟨fun x y ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hne
  · exact Joined.refl x
  · obtain ⟨γ, -⟩ := InjectivelyPathConnectedSpace.exists_path x y hne
    exact ⟨γ⟩

end PiBase
