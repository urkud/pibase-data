module

public import Mathlib
public import PiBase.Properties.HasPointWithUniqueNeighborhood
public import PiBase.Properties.HomogeneousSpace

/-!
# T000552: Has a point with a unique neighborhood ∧ Homogeneous ⇒ Indiscrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a point with a unique neighborhood ∧ Homogeneous ⇒ Indiscrete -/
@[pibase topology T000552]
theorem indiscreteTopology_of_hasPointWithUniqueNeighborhood_of_homogeneousSpace (X : Type*)
    [TopologicalSpace X] [HasPointWithUniqueNeighborhood X] [HomogeneousSpace X] :
    IndiscreteTopology X := by
  obtain ⟨p, hp⟩ := HasPointWithUniqueNeighborhood.exists_nhds_eq_top (X := X)
  refine ⟨eq_top_iff.2 fun U hU ↦ ?_⟩
  have hU : IsOpen U := hU
  rw [TopologicalSpace.isOpen_top_iff]
  rcases U.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact .inl h
  obtain ⟨φ, hφ⟩ := HomogeneousSpace.exists_homeomorph p x
  have : 𝓝 x = ⊤ := by rw [← hφ, ← φ.map_nhds_eq, hp, Filter.map_top, φ.range_coe, principal_univ]
  have hUx : U ∈ 𝓝 x := hU.mem_nhds hx
  rw [this, mem_top] at hUx
  exact .inr hUx

end PiBase
