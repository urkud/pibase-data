module

public import Mathlib
public import PiBase.Properties.LocallyOrderableSpace
public import PiBase.Properties.OrderableSpace

/-!
# T000750: LOTS ⇒ Locally orderable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- LOTS ⇒ Locally orderable

Proof adapted from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T750/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000750]
theorem locallyOrderableSpace_of_orderableSpace (X : Type*) [TopologicalSpace X]
    [OrderableSpace X] :
    LocallyOrderableSpace X := by
  obtain ⟨_, _⟩ := OrderableSpace.exists_order (X := X)
  exact ⟨fun x ↦ ⟨univ, univ_mem, ⟨⟨inferInstance, orderTopology_of_ordConnected⟩⟩⟩⟩

end PiBase
