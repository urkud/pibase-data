module

public import Mathlib
public import PiBase.Properties.HasPointWithUniqueNeighborhood

/-!
# T000601: Has a point with a unique neighborhood ⇒ Contractible
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a point with a unique neighborhood ⇒ Contractible -/
@[pibase topology T000601]
theorem contractibleSpace_of_hasPointWithUniqueNeighborhood (X : Type*) [TopologicalSpace X]
    [HasPointWithUniqueNeighborhood X] :
    ContractibleSpace X := by
  obtain ⟨p, hp⟩ := HasPointWithUniqueNeighborhood.exists_nhds_eq_top (X := X)
  classical
  have hU : ∀ U : Set X, IsOpen U → p ∈ U → U = univ := by
    intro U hU hpU
    have h1 : U ∈ 𝓝 p := hU.mem_nhds hpU
    rw [hp] at h1
    simpa using h1
  have hc : Continuous (fun q : unitInterval × X => if q.1 = 1 then p else q.2) := by
    rw [continuous_def]
    intro U hUo
    by_cases hpU : p ∈ U
    · rw [hU U hUo hpU]; simp
    · have : (fun q : unitInterval × X => if q.1 = 1 then p else q.2) ⁻¹' U
          = {t : unitInterval | t ≠ 1} ×ˢ U := by
        ext ⟨t, x⟩
        by_cases ht : t = 1 <;> simp [ht, hpU]
      rw [this]
      exact (isOpen_ne).prod hUo
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨p, ⟨⟨⟨_, hc⟩, ?_, ?_⟩⟩⟩
  · intro x; have : (0 : unitInterval) ≠ 1 := by simp
    simp [this]
  · intro x; simp

end PiBase
