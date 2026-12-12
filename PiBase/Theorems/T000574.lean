module

public import Mathlib
public import PiBase.Properties.AlmostDiscreteSpace
public import PiBase.Properties.UltraparacompactSpace

/-!
# T000574: Almost discrete ⇒ Ultraparacompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Almost discrete ⇒ Ultraparacompact -/
@[pibase topology T000574]
theorem ultraparacompactSpace_of_almostDiscreteSpace (X : Type*) [TopologicalSpace X]
    [AlmostDiscreteSpace X] :
    UltraparacompactSpace X := by
  obtain ⟨p, hp, hiso⟩ := AlmostDiscreteSpace.exists_point (X := X)
  refine ⟨fun 𝒰 h𝒰 => ?_⟩
  have hcov : ∀ x, ∃ U ∈ 𝒰, x ∈ U := fun x => mem_sUnion.1 (h𝒰.2.symm ▸ mem_univ x)
  obtain ⟨U0, hU0, hpU0⟩ := hcov p
  have hnp : ∀ x ∉ U0, x ≠ p := fun x hx e => hx (e ▸ hpU0)
  refine ⟨insert U0 ((fun x => ({x} : Set X)) '' U0ᶜ), ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro V (rfl | ⟨x, hx, rfl⟩)
    · exact h𝒰.1 _ hU0
    · exact hiso x (hnp x hx)
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ U0
    · exact ⟨U0, mem_insert _ _, hx⟩
    · exact ⟨{x}, mem_insert_of_mem _ ⟨x, hx, rfl⟩, rfl⟩
  · rintro V (rfl | ⟨x, hx, rfl⟩)
    · exact ⟨V, hU0, subset_rfl⟩
    · obtain ⟨U, hU, hxU⟩ := hcov x
      exact ⟨U, hU, singleton_subset_iff.2 hxU⟩
  · rintro V (rfl | ⟨x, hx, rfl⟩) W (rfl | ⟨y, hy, rfl⟩) hne
    · exact absurd rfl hne
    · exact disjoint_singleton_right.2 hy
    · exact disjoint_singleton_left.2 hx
    · have : x ≠ y := fun e => hne (by rw [e])
      exact disjoint_singleton.2 this

end PiBase
