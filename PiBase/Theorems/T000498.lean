module

public import Mathlib
public import PiBase.Properties.LocallyRelativelyCompactSpace

/-!
# T000498: Hyperconnected ∧ Locally relatively compact ⇒ Compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hyperconnected ∧ Locally relatively compact ⇒ Compact -/
@[pibase topology T000498]
theorem compactSpace_of_preirreducibleSpace_of_locallyRelativelyCompactSpace (X : Type*)
    [TopologicalSpace X] [PreirreducibleSpace X] [LocallyRelativelyCompactSpace X] :
    CompactSpace X := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · infer_instance
  obtain ⟨s, ⟨hs, hc⟩, -⟩ := (LocallyRelativelyCompactSpace.hasBasis x).mem_iff.mp univ_mem
  have hd : Dense (interior s) := isOpen_interior.dense ⟨x, mem_interior_iff_mem_nhds.mpr hs⟩
  have : closure s = univ :=
    eq_univ_of_univ_subset (hd.closure_eq ▸ closure_mono interior_subset)
  exact ⟨this ▸ hc⟩

end PiBase
