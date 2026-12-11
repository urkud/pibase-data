module

public import Mathlib
public import PiBase.Properties.ZeroDimensionalSpace

/-!
# T000054: Zero dimensional ⇒ Completely regular
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Zero dimensional ⇒ Completely regular -/
@[pibase topology T000054]
theorem completelyRegularSpace_of_zeroDimensionalSpace (X : Type*) [TopologicalSpace X]
    [ZeroDimensionalSpace X] :
    CompletelyRegularSpace X := by
  refine ⟨fun x K hK hx ↦ ?_⟩
  obtain ⟨U, hU, hxU, hUK⟩ :=
    ZeroDimensionalSpace.isTopologicalBasis.exists_subset_of_mem_open hx hK.isOpen_compl
  refine ⟨Uᶜ.indicator 1, hU.compl.continuous_indicator continuous_const, by simp [hxU],
    fun y hy ↦ ?_⟩
  simp [indicator_of_mem (show y ∈ Uᶜ from fun h ↦ hUK h hy)]

end PiBase
