module

public import Mathlib
public import PiBase.Properties.HasPointWithUniqueNeighborhood
public import PiBase.Properties.InjectivelyPathConnectedSpace
public import PiBase.Properties.LocallyInjectivelyPathConnectedSpace

/-!
# T000676: Has a point with a unique neighborhood ∧ Locally injectively path connected ⇒ Injectively
  path connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a point with a unique neighborhood ∧ Locally injectively path connected ⇒ Injectively path
connected -/
@[pibase topology T000676]
theorem injectivelyPathConnectedSpace_of_hasPointWithUniqueNeighborhood_of_locallyInjectivelyPathConnectedSpace
    (X : Type*) [TopologicalSpace X] [HasPointWithUniqueNeighborhood X]
    [LocallyInjectivelyPathConnectedSpace X] :
    InjectivelyPathConnectedSpace X := by
  obtain ⟨p, hp⟩ := HasPointWithUniqueNeighborhood.exists_nhds_eq_top (X := X)
  obtain ⟨U, ⟨hUo, hU⟩, hpU, -⟩ := (LocallyInjectivelyPathConnectedSpace.isTopologicalBasis
    (X := X)).exists_subset_of_mem_open (mem_univ p) isOpen_univ
  have hUu : U = univ := by
    have : U ∈ 𝓝 p := hUo.mem_nhds hpU
    rwa [hp, Filter.mem_top] at this
  subst hUu
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hU.exists_path ⟨x, mem_univ _⟩ ⟨y, mem_univ _⟩ (by simpa using hxy)
  exact ⟨γ.map (Homeomorph.Set.univ X).continuous,
    (Homeomorph.Set.univ X).injective.comp hγ⟩

end PiBase
