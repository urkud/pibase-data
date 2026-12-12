module

public import Mathlib
public import PiBase.Properties.LocallySimplyConnectedSpace
public import PiBase.Properties.WeaklyLocallySimplyConnectedSpace

/-!
# T000853: Locally simply connected ⇒ Weakly locally simply connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally simply connected ⇒ Weakly locally simply connected

Proof adapted from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T853/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000853]
theorem weaklyLocallySimplyConnectedSpace_of_locallySimplyConnectedSpace (X : Type*)
    [TopologicalSpace X] [LocallySimplyConnectedSpace X] :
    WeaklyLocallySimplyConnectedSpace X := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, ⟨hUo, hU⟩, hxU, -⟩ :=
    LocallySimplyConnectedSpace.isTopologicalBasis.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
  exact ⟨U, hUo.mem_nhds hxU, hU⟩

end PiBase
