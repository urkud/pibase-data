module

public import Mathlib

/-!
# T000051: Hyperconnected ⇒ Locally connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hyperconnected ⇒ Locally connected -/
@[pibase topology T000051]
theorem locallyConnectedSpace_of_preirreducibleSpace (X : Type*) [TopologicalSpace X]
    [PreirreducibleSpace X] :
    LocallyConnectedSpace X := by
  refine locallyConnectedSpace_iff_subsets_isOpen_isConnected.2 fun x U hU ↦
    ⟨interior U, interior_subset, isOpen_interior, mem_interior_iff_mem_nhds.2 hU, ?_⟩
  exact ⟨⟨x, mem_interior_iff_mem_nhds.2 hU⟩, (PreirreducibleSpace.isPreirreducible_univ.open_subset
    isOpen_interior (subset_univ _)).isPreconnected⟩

end PiBase
