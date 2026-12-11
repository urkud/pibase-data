module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties
public import PiBase.Spaces.ParticularPointThree

/-!
# Traits of `ParticularPointThree` (S000007)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase.ParticularPointThree

/-- Open sets of `ParticularPointThree`: a set is open iff it is empty or contains `0`. -/
theorem isOpen_iff {s : Set ParticularPointThree} :
    IsOpen s ↔ s = ∅ ∨ WithTopology.toTopology _ 0 ∈ s := by
  rw [WithTopology.isOpen_iff]
  change _ = ∅ ∨ 0 ∈ _ ↔ _
  rw [← preimage_empty, (WithTopology.toTopology_surjective _).preimage_injective.eq_iff]
  rfl

theorem isPreirreducible_of_mem {s : Set ParticularPointThree}
    (hs : WithTopology.toTopology _ 0 ∈ s) : IsPreirreducible s := by
  intro u v hu hv ⟨x, hxs, hxu⟩ ⟨y, hys, hyv⟩
  rcases isOpen_iff.1 hu with rfl | hu
  · simp at hxu
  rcases isOpen_iff.1 hv with rfl | hv
  · simp at hyv
  exact ⟨_, hs, hu, hv⟩

instance : DiscreteTopology ({WithTopology.toTopology _ 0}ᶜ : Set ParticularPointThree) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  rw [isOpen_induced_iff]
  refine ⟨{x.1, WithTopology.toTopology _ 0}, isOpen_iff.2 (.inr (by simp)), ?_⟩
  ext y
  simp only [mem_preimage, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (h | h)
    · exact Subtype.ext h
    · exact absurd h y.2
  · rintro rfl; exact .inl rfl

/-- S000007 has P000175. -/
@[pibase_trait]
theorem cardinalityGeThree : CardinalityGeThree ParticularPointThree :=
  ⟨by rw [mk_congr (WithTopology.equiv (Fin 3) _)]; simp⟩

/-- S000007 has P000176 false. -/
@[pibase_trait]
theorem not_cardinalityGeFour : ¬CardinalityGeFour ParticularPointThree := by
  rintro ⟨h⟩
  rw [mk_congr (WithTopology.equiv (Fin 3) _)] at h
  simp at h
  norm_num at h

/-- S000007 has P000040 false. -/
@[pibase_trait]
theorem not_ultraconnectedSpace :
    ¬UltraconnectedSpace ParticularPointThree := by
  intro h
  have hc (i : Fin 3) (hi : i ≠ 0) :
      IsClosed ({WithTopology.toTopology _ i} : Set ParticularPointThree) := by
    rw [WithTopology.isClosed_iff]
    exact @IsClosed.mk _ (particularPointTopology 0) _
      (Or.inr fun h0 ↦ hi (WithTopology.toTopology_injective _ h0).symm)
  obtain ⟨x, hx1, hx2⟩ := h.inter_nonempty _ _ (hc 1 (by decide)) (hc 2 (by decide))
    (singleton_nonempty _) (singleton_nonempty _)
  rw [mem_singleton_iff] at hx1 hx2
  exact absurd (WithTopology.toTopology_injective _ (hx1.symm.trans hx2)) (by decide)

/-- S000007 has P000045. -/
@[pibase_trait]
theorem hasDispersionPoint : HasDispersionPoint ParticularPointThree where
  isPreconnected_univ := (isPreirreducible_of_mem (mem_univ _)).isPreconnected
  exists_dispersionPoint := ⟨WithTopology.toTopology _ 0, inferInstance⟩

/-- S000007 has P000126. -/
@[pibase_trait]
theorem doorSpace : DoorSpace ParticularPointThree where
  isOpen_or_isClosed s := by
    by_cases h : WithTopology.toTopology _ 0 ∈ s
    · exact .inl (isOpen_iff.2 (.inr h))
    · exact .inr ⟨isOpen_iff.2 (.inr h)⟩

end PiBase.ParticularPointThree
