module

public import Mathlib
public import PiBase.Properties.HasGDeltaPoints

/-!
# T000500: Has points $G_\delta$ ⇒ $T_1$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has points $G_\delta$ ⇒ $T_1$ -/
@[pibase topology T000500]
theorem t1Space_of_hasGDeltaPoints (X : Type*) [TopologicalSpace X] [HasGDeltaPoints X] :
    T1Space X := by
  refine t1Space_iff_exists_open.mpr fun x y hxy ↦ ?_
  obtain ⟨T, hTo, -, hT⟩ := HasGDeltaPoints.isGδ_singleton x
  have hy : y ∉ ⋂₀ T := by rw [← hT]; exact Ne.symm hxy
  have hx : x ∈ ⋂₀ T := by rw [← hT]; exact mem_singleton x
  rw [mem_sInter] at hy hx
  push Not at hy
  obtain ⟨U, hU, hyU⟩ := hy
  exact ⟨U, hTo U hU, hx U hU, hyU⟩

end PiBase
