module

public import Mathlib
public import PiBase.Properties.HasIsolatedPoint
public import PiBase.Properties.ScatteredSpace

/-!
# T000306: Scattered ∧ ¬Empty ⇒ Has an isolated point
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Scattered ∧ ¬Empty ⇒ Has an isolated point -/
@[pibase topology T000306]
theorem hasIsolatedPoint_of_scatteredSpace_of_not_isEmpty (X : Type*) [TopologicalSpace X]
    [ScatteredSpace X] (h : ¬IsEmpty X) :
    HasIsolatedPoint X := by
  obtain ⟨x⟩ := not_isEmpty_iff.1 h
  obtain ⟨y, -, U, hU, hUy⟩ := ScatteredSpace.exists_isolated (univ : Set X) ⟨x, trivial⟩
  rw [inter_univ] at hUy
  exact ⟨y, hUy ▸ hU⟩


end PiBase
