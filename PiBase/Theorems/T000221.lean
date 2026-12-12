module

public import Mathlib
public import PiBase.Properties.CountableSetsDiscrete

/-!
# T000221: Countable sets are discrete ⇒ $T_1$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countable sets are discrete ⇒ $T_1$ -/
@[pibase topology T000221]
theorem t1Space_of_countableSetsDiscrete (X : Type*) [TopologicalSpace X]
    [CountableSetsDiscrete X] :
    T1Space X := by
  refine t1Space_iff_exists_open.2 fun x y hxy ↦ ?_
  have := CountableSetsDiscrete.discreteTopology ({x, y} : Set X) (by simp)
  have hy : IsOpen ({⟨x, by simp⟩} : Set ({x, y} : Set X)) := isOpen_discrete _
  obtain ⟨U, hU, hUy⟩ := isOpen_induced_iff.1 hy
  refine ⟨U, hU, ?_, ?_⟩
  · have : (⟨x, by simp⟩ : ({x, y} : Set X)) ∈ Subtype.val ⁻¹' U := hUy ▸ rfl
    exact this
  · intro hy
    have : (⟨y, by simp⟩ : ({x, y} : Set X)) ∈ Subtype.val ⁻¹' U := hy
    rw [hUy] at this
    exact hxy (congrArg Subtype.val this).symm


end PiBase
