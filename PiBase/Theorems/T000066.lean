module

public import Mathlib
public import PiBase.Properties.GOSpace
public import PiBase.Properties.OrderableSpace

/-!
# T000066: LOTS ⇒ GO-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- LOTS ⇒ GO-space

Proof adapted from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T66/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000066]
theorem goSpace_of_orderableSpace (X : Type*) [TopologicalSpace X] [OrderableSpace X] :
    GOSpace X := by
  obtain ⟨_, _⟩ := OrderableSpace.exists_order (X := X)
  refine @GOSpace.mk X _ inferInstance ⟨inferInstance, fun x ↦ ?_⟩
  refine Filter.HasBasis.to_hasBasis' (Filter.basis_sets (𝓝 x)) (fun U hU ↦ ?_) fun s hs ↦ hs.1
  exact ⟨ordConnectedComponent U x, ⟨ordConnectedComponent_mem_nhds.2 hU,
    inferInstance⟩, ordConnectedComponent_subset⟩

end PiBase
