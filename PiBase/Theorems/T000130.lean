module

public import Mathlib
public import PiBase.Properties.HasSigmaLocallyFiniteBase

/-!
# T000130: Has a $\sigma$-locally finite base ⇒ First countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a $\sigma$-locally finite base ⇒ First countable -/
@[pibase topology T000130]
theorem firstCountableTopology_of_hasSigmaLocallyFiniteBase (X : Type*) [TopologicalSpace X]
    [HasSigmaLocallyFiniteBase X] :
    FirstCountableTopology X := by
  obtain ⟨B, hB, 𝒱, rfl, h𝒱⟩ := HasSigmaLocallyFiniteBase.exists_basis (X := X)
  refine ⟨fun x ↦ HasCountableBasis.isCountablyGenerated ⟨hB.nhds_hasBasis, ?_⟩⟩
  refine Countable.mono (s₂ := ⋃ n, (↑) '' {V : 𝒱 n | x ∈ (V : Set X)}) ?_
    (countable_iUnion fun n ↦ ((h𝒱 n).point_finite x).image _ |>.countable)
  rintro V ⟨hV, hxV⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 hV
  exact mem_iUnion.2 ⟨n, ⟨V, hn⟩, hxV, rfl⟩


end PiBase
