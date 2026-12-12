module

public import Mathlib
public import PiBase.Properties.Common

/-!
# Open partitions and clopen sets
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

variable {X : Type*} [TopologicalSpace X]

/-- The union of any subfamily of a pairwise disjoint open cover is clopen. -/
lemma isClopen_sUnion_of_pairwiseDisjoint {𝒱 : Set (Set X)} (h𝒱 : IsOpenSetCover 𝒱)
    (hd : 𝒱.PairwiseDisjoint id) (𝒲 : Set (Set X)) (h𝒲 : 𝒲 ⊆ 𝒱) : IsClopen (⋃₀ 𝒲) := by
  refine ⟨?_, isOpen_sUnion fun V hV => h𝒱.1 V (h𝒲 hV)⟩
  rw [← isOpen_compl_iff]
  have : (⋃₀ 𝒲)ᶜ = ⋃₀ (𝒱 \ 𝒲) := by
    ext x
    simp only [mem_compl_iff, mem_sUnion, not_exists, not_and, Set.mem_sdiff]
    constructor
    · intro hx
      have : x ∈ ⋃₀ 𝒱 := by rw [h𝒱.2]; trivial
      obtain ⟨V, hV, hxV⟩ := this
      exact ⟨V, ⟨hV, fun h => hx V h hxV⟩, hxV⟩
    · rintro ⟨V, ⟨hV, hV'⟩, hxV⟩ W hW hxW
      have : V = W := by
        by_contra hne
        exact disjoint_left.1 (hd hV (h𝒲 hW) hne) hxV hxW
      exact hV' (this ▸ hW)
  rw [this]
  exact isOpen_sUnion fun V hV => h𝒱.1 V hV.1

end PiBase
