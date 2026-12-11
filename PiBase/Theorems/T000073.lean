module

public import Mathlib
public import PiBase.Properties.ZeroDimensionalSpace

/-!
# T000073: Zero dimensional ∧ $T_0$ ⇒ Totally separated
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Zero dimensional ∧ $T_0$ ⇒ Totally separated -/
@[pibase topology T000073]
theorem totallySeparatedSpace_of_zeroDimensionalSpace_of_t0Space (X : Type*) [TopologicalSpace X]
    [ZeroDimensionalSpace X] [T0Space X] :
    TotallySeparatedSpace X := by
  refine totallySeparatedSpace_iff_exists_isClopen.2 fun x y hxy ↦ ?_
  have hB := ZeroDimensionalSpace.isTopologicalBasis (X := X)
  obtain ⟨U, hU, hxy'⟩ := exists_isOpen_xor_mem hxy
  rcases hxy' with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · obtain ⟨V, hV, hxV, hVU⟩ := hB.exists_subset_of_mem_open hx hU
    exact ⟨V, hV, hxV, fun h ↦ hy (hVU h)⟩
  · obtain ⟨V, hV, hyV, hVU⟩ := hB.exists_subset_of_mem_open hy hU
    exact ⟨Vᶜ, hV.compl, fun h ↦ hx (hVU h), by rwa [compl_compl]⟩

end PiBase
