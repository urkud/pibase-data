module

public import Mathlib
public import PiBase.Properties.CountablyParacompactSpace

/-!
# T000670: Countably paracompact ∧ Hyperconnected ⇒ Countably compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countably paracompact ∧ Hyperconnected ⇒ Countably compact -/
@[pibase topology T000670]
theorem countablyCompactSpace_of_countablyParacompactSpace_of_preirreducibleSpace (X : Type*)
    [TopologicalSpace X] [CountablyParacompactSpace X] [PreirreducibleSpace X] :
    CountablyCompactSpace X := by
  refine ⟨isCountablyCompact_iff_countable_open_cover.2 fun U hUo hU ↦ ?_⟩
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨∅, by simp [eq_empty_of_isEmpty]⟩
  obtain ⟨𝒱, ⟨h𝒱o, h𝒱c⟩, h𝒱r, h𝒱l⟩ := CountablyParacompactSpace.exists_refinement
    (Set.range U) ⟨by rintro _ ⟨n, rfl⟩; exact hUo n, eq_univ_of_univ_subset
      (by simpa [sUnion_range] using hU)⟩ (countable_range U)
  obtain ⟨W, hW, hWfin⟩ := h𝒱l x₀
  have hn : ∀ V : 𝒱, ∃ n, V.1 ⊆ U n := fun V ↦ by
    obtain ⟨_, ⟨n, rfl⟩, h⟩ := h𝒱r V.1 V.2
    exact ⟨n, h⟩
  choose n hn using hn
  refine ⟨hWfin.toFinset.image n, fun x _ ↦ ?_⟩
  obtain ⟨V, hV, hxV⟩ := mem_sUnion.1 (h𝒱c ▸ mem_univ x)
  obtain ⟨w, -, hw1, hw2⟩ := PreirreducibleSpace.isPreirreducible_univ V (interior W)
    (h𝒱o V hV) isOpen_interior ⟨x, mem_univ _, hxV⟩
    ⟨x₀, mem_univ _, mem_interior_iff_mem_nhds.2 hW⟩
  simp only [mem_iUnion]
  refine ⟨n ⟨V, hV⟩, Finset.mem_image.2 ⟨⟨V, hV⟩, ?_, rfl⟩, hn _ hxV⟩
  rw [Set.Finite.mem_toFinset]
  exact ⟨w, hw1, interior_subset hw2⟩

end PiBase
