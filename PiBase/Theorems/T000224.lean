module

public import Mathlib
public import PiBase.Properties.LocallyRelativelyCompactSpace

/-!
# T000224: Weakly locally compact ∧ Regular ⇒ Locally relatively compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Weakly locally compact ∧ Regular ⇒ Locally relatively compact -/
@[pibase topology T000224]
theorem locallyRelativelyCompactSpace_of_weaklyLocallyCompactSpace_of_regularSpace (X : Type*)
    [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [RegularSpace X] :
    LocallyRelativelyCompactSpace X := by
  exact ⟨fun x ↦ (compact_basis_nhds x).to_hasBasis
    (fun s hs ↦ ⟨s, ⟨hs.1, hs.2.closure⟩, subset_rfl⟩)
    fun s hs ↦ (compact_basis_nhds x).mem_iff.1 hs.1⟩


end PiBase
