module

public import Mathlib
public import PiBase.Lemmas.Ordinal
public import PiBase.Properties.OrdinalSpace
public import PiBase.Properties.ScatteredSpace

/-!
# T000491: Ordinal space ⇒ Scattered
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Ordinal space ⇒ Scattered -/
@[pibase topology T000491]
theorem scatteredSpace_of_ordinalSpace (X : Type*) [TopologicalSpace X] [OrdinalSpace X] :
    ScatteredSpace X := by
  obtain ⟨lo, hwf, hot⟩ := OrdinalSpace.exists_order (X := X)
  refine ⟨fun S hS ↦ ?_⟩
  obtain ⟨m, hm, hmin⟩ := wellFounded_lt.has_min S hS
  refine ⟨m, hm, Iic m, isOpen_Iic_of_wellFoundedLT m, ?_⟩
  ext z
  simp only [mem_inter_iff, mem_Iic, mem_singleton_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 (not_lt.mp (hmin z h2)), ?_⟩
  rintro rfl
  exact ⟨le_rfl, hm⟩

end PiBase
