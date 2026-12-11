module

public import Mathlib
public import PiBase.Properties.PseudoradialSpace
public import PiBase.Properties.RadialSpace

/-!
# T000205: Radial ⇒ Pseudoradial
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Radial ⇒ Pseudoradial -/
@[pibase topology T000205]
theorem pseudoradialSpace_of_radialSpace (X : Type*) [TopologicalSpace X] [RadialSpace X] :
    PseudoradialSpace X := by
  refine ⟨fun A hA ↦ isClosed_of_closure_subset fun p hp ↦ ?_⟩
  obtain ⟨ι, _, _, _, _, s, hsA, hs⟩ := RadialSpace.exists_seq A p hp
  exact hA ι s p hsA hs


end PiBase
