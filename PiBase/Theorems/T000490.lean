module

public import Mathlib
public import PiBase.Properties.OrdinalSpace

/-!
# T000490: Ordinal space ⇒ Weakly locally compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Ordinal space ⇒ Weakly locally compact -/
@[pibase topology T000490]
theorem weaklyLocallyCompactSpace_of_ordinalSpace (X : Type*) [TopologicalSpace X]
    [OrdinalSpace X] :
    WeaklyLocallyCompactSpace X := by
  obtain ⟨lo, hwf, hot⟩ := OrdinalSpace.exists_order (X := X)
  refine ⟨fun x ↦ ?_⟩
  have : Nonempty X := ⟨x⟩
  let : OrderBot X := WellFoundedLT.toOrderBot X
  let : ConditionallyCompleteLinearOrderBot X :=
    WellFoundedLT.conditionallyCompleteLinearOrderBot X
  by_cases h : ∃ y, x < y
  · obtain ⟨y, hy⟩ := h
    exact ⟨Icc ⊥ y, isCompact_Icc,
      mem_of_superset (isOpen_Iio.mem_nhds hy) fun z hz ↦ ⟨bot_le, le_of_lt hz⟩⟩
  · push Not at h
    refine ⟨Icc ⊥ x, isCompact_Icc, ?_⟩
    convert univ_mem
    exact eq_univ_of_forall fun z ↦ ⟨bot_le, h z⟩

end PiBase
