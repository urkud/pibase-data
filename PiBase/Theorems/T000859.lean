module

public import Mathlib
public import PiBase.Properties.HasOpenPathComponents
public import PiBase.Properties.WeaklyLocallySimplyConnectedSpace

/-!
# T000859: Weakly locally simply connected ⇒ Has open path components
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Weakly locally simply connected ⇒ Has open path components

Proof ported from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T859/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000859]
theorem hasOpenPathComponents_of_weaklyLocallySimplyConnectedSpace (X : Type*)
    [TopologicalSpace X] [WeaklyLocallySimplyConnectedSpace X] :
    HasOpenPathComponents X := by
  refine ⟨fun x => isOpen_iff_mem_nhds.mpr fun y hy => ?_⟩
  obtain ⟨U, hU, hS⟩ := WeaklyLocallySimplyConnectedSpace.exists_nhds y
  have hyU : y ∈ U := mem_of_mem_nhds hU
  have hS' : SimplyConnectedSpace U := by
    rcases hS.isEmpty_or with h | h
    · exact (h.false ⟨y, hyU⟩).elim
    · exact h
  have hpc : IsPathConnected U := IsSimplyConnected.isPathConnected hS'
  refine Filter.mem_of_superset hU fun z hz => ?_
  have h1 : Joined y z := (hpc.joinedIn y hyU z hz).joined
  have h2 : Joined x y := hy
  exact h2.trans h1

end PiBase
