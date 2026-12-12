module

public import Mathlib
public import PiBase.Lemmas.Ordinal
public import PiBase.Properties.OrdinalSpace
public import PiBase.Properties.WellBasedSpace

/-!
# T000492: Ordinal space ⇒ Well-based
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Ordinal space ⇒ Well-based -/
@[pibase topology T000492]
theorem wellBasedSpace_of_ordinalSpace (X : Type*) [TopologicalSpace X] [OrdinalSpace X] :
    WellBasedSpace X := by
  obtain ⟨lo, hwf, hot⟩ := OrdinalSpace.exists_order (X := X)
  refine ⟨fun x ↦ ⟨insert (Iic x) ((fun y ↦ Ioc y x) '' Iio x), ⟨fun t ↦ ?_⟩, ?_⟩⟩
  · have hIic : Iic x ∈ 𝓝 x := (isOpen_Iic_of_wellFoundedLT x).mem_nhds le_rfl
    constructor
    · intro ht
      by_cases hx : ∃ l, l < x
      · obtain ⟨l, hl, hlt⟩ := exists_Ioc_subset_of_mem_nhds ht hx
        exact ⟨_, mem_insert_of_mem _ ⟨l, hl, rfl⟩, hlt⟩
      · push Not at hx
        refine ⟨Iic x, mem_insert _ _, fun z hz ↦ ?_⟩
        rw [le_antisymm hz (hx z)]
        exact mem_of_mem_nhds ht
    · rintro ⟨s, hs, hst⟩
      refine mem_of_superset ?_ hst
      rcases hs with rfl | ⟨y, hy, rfl⟩
      · exact hIic
      · exact inter_mem (isOpen_Ioi.mem_nhds hy) hIic
  · rintro s (rfl | ⟨y, hy, rfl⟩) s' (rfl | ⟨y', hy', rfl⟩) -
    · exact Or.inl le_rfl
    · exact Or.inr Ioc_subset_Iic_self
    · exact Or.inl Ioc_subset_Iic_self
    · rcases le_total y y' with h | h
      · exact Or.inr (Ioc_subset_Ioc_left h)
      · exact Or.inl (Ioc_subset_Ioc_left h)

end PiBase
