module

public import Mathlib
public import PiBase.Properties.OmegaLindelofSpace

/-!
# T000360: $\omega$-Lindelöf ⇒ Lindelöf
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $\omega$-Lindelöf ⇒ Lindelöf -/
@[pibase topology T000360]
theorem lindelofSpace_of_omegaLindelofSpace (X : Type*) [TopologicalSpace X]
    [OmegaLindelofSpace X] :
    LindelofSpace X := by
  refine ⟨isLindelof_of_countable_subcover fun {ι} U hUo hU ↦ ?_⟩
  classical
  let g : Finset ι → Set X := fun s ↦ ⋃ i ∈ s, U i
  by_cases hfin : ∃ s, g s = univ
  · obtain ⟨s, hs⟩ := hfin
    exact ⟨s, s.countable_toSet, hs ▸ subset_rfl⟩
  push Not at hfin
  have hi : ∀ x, ∃ i, x ∈ U i := fun x ↦ mem_iUnion.1 (hU (mem_univ x))
  choose i hi using hi
  have hω : IsOmegaCover (range g) := by
    refine ⟨?_, fun ⟨s, hs⟩ ↦ hfin s hs, fun F hF ↦ ⟨g (hF.toFinset.image i), mem_range_self _,
      fun x hx ↦ ?_⟩⟩
    · rintro _ ⟨s, rfl⟩
      exact isOpen_biUnion fun j _ ↦ hUo j
    · exact mem_iUnion₂.2 ⟨i x, Finset.mem_image_of_mem _ (hF.mem_toFinset.2 hx), hi x⟩
  obtain ⟨𝒱, h𝒱, hc, h𝒱ω⟩ := OmegaLindelofSpace.exists_countable _ hω
  have hs : ∀ V, ∃ s, V ∈ 𝒱 → g s = V := fun V ↦ by
    by_cases hV : V ∈ 𝒱
    · obtain ⟨s, hs⟩ := h𝒱 hV
      exact ⟨s, fun _ ↦ hs⟩
    · exact ⟨∅, fun h ↦ (hV h).elim⟩
  choose s hs using hs
  refine ⟨⋃ V ∈ 𝒱, (s V : Set ι), hc.biUnion fun V _ ↦ (s V).countable_toSet, fun x _ ↦ ?_⟩
  obtain ⟨V, hV, hxV⟩ := h𝒱ω.2.2 {x} (finite_singleton x)
  rw [← hs V hV] at hxV
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (hxV rfl)
  exact mem_iUnion₂.2 ⟨j, mem_iUnion₂.2 ⟨V, hV, hj⟩, hxj⟩

end PiBase
