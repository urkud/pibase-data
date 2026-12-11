module

public import Mathlib
public import PiBase.Properties.LocallyRelativelyCompactSpace

/-!
# T000007: Locally relatively compact ⇒ Weakly locally compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally relatively compact ⇒ Weakly locally compact -/
@[pibase topology T000007]
theorem weaklyLocallyCompactSpace_of_locallyRelativelyCompactSpace (X : Type*)
    [TopologicalSpace X] [LocallyRelativelyCompactSpace X] :
    WeaklyLocallyCompactSpace X := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨s, hs, hc⟩ := (LocallyRelativelyCompactSpace.hasBasis x).ex_mem
  exact ⟨closure s, hc, mem_of_superset hs subset_closure⟩

end PiBase
