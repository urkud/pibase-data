module

public import Mathlib
public import PiBase.Properties.HasPointWithUniqueNeighborhood
public import PiBase.Properties.UltraparacompactSpace

/-!
# T000599: Has a point with a unique neighborhood ⇒ Ultraparacompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a point with a unique neighborhood ⇒ Ultraparacompact -/
@[pibase topology T000599]
theorem ultraparacompactSpace_of_hasPointWithUniqueNeighborhood (X : Type*) [TopologicalSpace X]
    [HasPointWithUniqueNeighborhood X] :
    UltraparacompactSpace X := by
  obtain ⟨p, hp⟩ := HasPointWithUniqueNeighborhood.exists_nhds_eq_top (X := X)
  refine ⟨fun 𝒰 h𝒰 => ⟨{univ}, ⟨by simp [isOpen_univ], by simp⟩, ?_, by simp⟩⟩
  intro V hV
  rw [mem_singleton_iff] at hV
  subst hV
  have : p ∈ ⋃₀ 𝒰 := by rw [h𝒰.2]; trivial
  obtain ⟨U, hU, hpU⟩ := this
  refine ⟨U, hU, ?_⟩
  have h1 : U ∈ 𝓝 p := (h𝒰.1 U hU).mem_nhds hpU
  rw [hp] at h1
  simp at h1
  exact h1.ge

end PiBase
