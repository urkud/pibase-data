module

public import Mathlib
public import PiBase.Properties.HasOpenConnectedComponents
public import PiBase.Properties.HasOpenPathComponents

/-!
# T000862: Has open path components ⇒ Has open connected components
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has open path components ⇒ Has open connected components

Proof adapted from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T862/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000862]
theorem hasOpenConnectedComponents_of_hasOpenPathComponents (X : Type*) [TopologicalSpace X]
    [HasOpenPathComponents X] :
    HasOpenConnectedComponents X := by
  refine ⟨fun x => ?_⟩
  have hclopen : IsClopen (pathComponent x) := by
    refine ⟨?_, HasOpenPathComponents.isOpen_pathComponent x⟩
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    refine Filter.mem_of_superset ((HasOpenPathComponents.isOpen_pathComponent z).mem_nhds
      (mem_pathComponent_self _)) fun w hw hwx => hz ?_
    exact (Joined.trans hwx hw.symm : Joined x z)
  have : connectedComponent x = pathComponent x :=
    (hclopen.connectedComponent_subset (mem_pathComponent_self _)).antisymm
      (pathComponent_subset_component x)
  rw [this]
  exact HasOpenPathComponents.isOpen_pathComponent x

end PiBase
