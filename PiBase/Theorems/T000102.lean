module

public import Mathlib
public import PiBase.Properties.WellBasedSpace

/-!
# T000102: First countable ⇒ Well-based
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- First countable ⇒ Well-based -/
@[pibase topology T000102]
theorem wellBasedSpace_of_firstCountableTopology (X : Type*) [TopologicalSpace X]
    [FirstCountableTopology X] :
    WellBasedSpace X := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨s, hs, hanti⟩ := (𝓝 x).exists_antitone_basis
  refine ⟨range s, ?_, ?_⟩
  · simpa [Function.comp_def] using hs.to_hasBasis
      (fun i _ ↦ ⟨s i, ⟨i, rfl⟩, subset_rfl⟩) fun t ⟨i, hi⟩ ↦ ⟨i, trivial, hi.le⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
    rcases le_total i j with h | h
    · exact .inr (hanti h)
    · exact .inl (hanti h)

end PiBase
