module

public import Mathlib
public import PiBase.Properties.LocallyRelativelyCompactSpace

/-!
# T000006: Compact ⇒ Locally relatively compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Compact ⇒ Locally relatively compact -/
@[pibase topology T000006]
theorem locallyRelativelyCompactSpace_of_compactSpace (X : Type*) [TopologicalSpace X]
    [CompactSpace X] :
    LocallyRelativelyCompactSpace X := by
  refine ⟨fun x ↦ ?_⟩
  simpa using (𝓝 x).basis_sets.restrict (q := fun s ↦ IsCompact (closure s))
    fun s hs ↦ ⟨s, hs, isClosed_closure.isCompact, subset_rfl⟩

end PiBase
