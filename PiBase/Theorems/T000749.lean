module

public import Mathlib
public import PiBase.Properties.HasGenericPoint
public import PiBase.Properties.HasPointWithUniqueNeighborhood
public import PiBase.Properties.SubparacompactSpace

/-!
# T000749: Has a generic point ∧ ¬Has a point with a unique neighborhood ⇒ ¬Subparacompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a generic point ∧ ¬Has a point with a unique neighborhood ⇒ ¬Subparacompact -/
@[pibase topology T000749]
theorem not_subparacompactSpace_of_hasGenericPoint_of_not_hasPointWithUniqueNeighborhood
    (X : Type*) [TopologicalSpace X] [HasGenericPoint X] (h : ¬HasPointWithUniqueNeighborhood X) :
    ¬SubparacompactSpace X := by
  intro hsub
  obtain ⟨p, hp⟩ := HasGenericPoint.exists_genericPoint (X := X)
  have hp' : closure {p} = (univ : Set X) := hp
  have hcov : IsOpenSetCover {U : Set X | IsOpen U ∧ U ≠ univ} := by
    refine ⟨fun U hU => hU.1, eq_univ_of_forall fun x => ?_⟩
    by_contra hx
    apply h
    refine ⟨⟨x, ?_⟩⟩
    refine top_unique fun s hs => ?_
    obtain ⟨U, hUs, hUo, hxU⟩ := mem_nhds_iff.1 hs
    by_contra hne
    exact hx ⟨U, ⟨hUo, fun h' => hne (Filter.mem_top.2 (eq_univ_of_univ_subset (h' ▸ hUs)))⟩, hxU⟩
  obtain ⟨𝒱, h1, h2, h3, -⟩ := SubparacompactSpace.exists_refinement _ hcov
  have : p ∈ ⋃₀ 𝒱 := by rw [h1]; trivial
  obtain ⟨V, hV, hpV⟩ := this
  obtain ⟨U, ⟨-, hU⟩, hVU⟩ := h3 V hV
  have : closure {p} ⊆ V := closure_minimal (singleton_subset_iff.2 hpV) (h2 V hV)
  rw [hp'] at this
  exact hU (eq_univ_of_univ_subset (this.trans hVU))

end PiBase
