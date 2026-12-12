module

public import Mathlib
public import PiBase.Properties.PresimplyConnectedSpace
public import PiBase.Properties.WeaklyLocallySimplyConnectedSpace

/-!
# T000858: Simply connected ⇒ Weakly locally simply connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Simply connected ⇒ Weakly locally simply connected

Proof adapted from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T858/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000858]
theorem weaklyLocallySimplyConnectedSpace_of_presimplyConnectedSpace (X : Type*)
    [TopologicalSpace X] [PresimplyConnectedSpace X] :
    WeaklyLocallySimplyConnectedSpace X := by
  refine ⟨fun x => ⟨Set.univ, Filter.univ_mem, ?_⟩⟩
  rcases PresimplyConnectedSpace.isEmpty_or (X := X) with h | h
  · exact ⟨Or.inl (by infer_instance)⟩
  · exact ⟨Or.inr ((Homeomorph.Set.univ X).toHomotopyEquiv.simplyConnectedSpace)⟩

end PiBase
