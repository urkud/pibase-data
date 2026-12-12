module

public import Mathlib
public import PiBase.Properties.PrepathConnectedSpace
public import PiBase.Properties.PresimplyConnectedSpace

/-!
# T000590: Simply connected ⇒ Path connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Simply connected ⇒ Path connected -/
@[pibase topology T000590]
theorem prepathConnectedSpace_of_presimplyConnectedSpace (X : Type*) [TopologicalSpace X]
    [PresimplyConnectedSpace X] :
    PrepathConnectedSpace X := by
  refine ⟨fun x y ↦ ?_⟩
  rcases PresimplyConnectedSpace.isEmpty_or (X := X) with h | h
  · exact h.elim x
  · exact PathConnectedSpace.joined x y

end PiBase
