module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.AlmostDiscreteSpace
public import PiBase.Properties.HasPointWithUniqueNeighborhood
public import PiBase.Properties.CardinalityGeFour
public import PiBase.Properties.CardinalityGeThree
public import PiBase.Spaces.ExcludedPointThree

/-!
# Traits of `ExcludedPointThree` (S000011)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase.ExcludedPointThree

/-- Open sets of `ExcludedPointThree`: a set is open iff it is the whole space or omits `0`. -/
theorem isOpen_iff {s : Set ExcludedPointThree} :
    IsOpen s ↔ s = Set.univ ∨ WithTopology.toTopology _ 0 ∉ s := by
  rw [WithTopology.isOpen_iff]
  change _ = Set.univ ∨ 0 ∉ _ ↔ _
  rw [← preimage_univ, (WithTopology.toTopology_surjective _).preimage_injective.eq_iff]
  rfl

/-- S000011 has P000175. -/
@[pibase_trait]
theorem cardinalityGeThree : CardinalityGeThree ExcludedPointThree :=
  ⟨by rw [mk_congr (WithTopology.equiv (Fin 3) _)]; simp⟩

/-- S000011 has P000176 false. -/
@[pibase_trait]
theorem not_cardinalityGeFour : ¬CardinalityGeFour ExcludedPointThree := by
  rintro ⟨h⟩
  rw [mk_congr (WithTopology.equiv (Fin 3) _)] at h
  simp at h
  norm_num at h

/-- S000011 has P000202. -/
@[pibase_trait]
theorem hasPointWithUniqueNeighborhood : HasPointWithUniqueNeighborhood ExcludedPointThree := by
  refine ⟨WithTopology.toTopology _ 0, eq_top_iff.2 <| le_nhds_iff.2 fun s hs ho ↦ ?_⟩
  rw [mem_top]
  exact (isOpen_iff.1 ho).resolve_right (not_not.2 hs)

/-- S000011 has P000203. -/
@[pibase_trait]
theorem almostDiscreteSpace : AlmostDiscreteSpace ExcludedPointThree := by
  refine ⟨WithTopology.toTopology _ 0, ?_, fun x hx ↦ isOpen_iff.2 (.inr fun h ↦ hx h.symm)⟩
  rw [isOpen_iff, not_or, not_not]
  refine ⟨fun h ↦ ?_, rfl⟩
  have : WithTopology.toTopology _ 1 ∈ ({WithTopology.toTopology _ 0} : Set ExcludedPointThree) :=
    h ▸ mem_univ _
  exact absurd (WithTopology.toTopology_injective _ this) (by decide)

end PiBase.ExcludedPointThree
