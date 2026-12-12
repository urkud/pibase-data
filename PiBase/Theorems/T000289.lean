module

public import Mathlib
public import PiBase.Properties.GDeltaSpace

/-!
# T000289: $G_\delta$ space ⇒ $R_0$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $G_\delta$ space ⇒ $R_0$ -/
@[pibase topology T000289]
theorem r0Space_of_gDeltaSpace (X : Type*) [TopologicalSpace X] [GDeltaSpace X] :
    R0Space X := by
  refine ⟨⟨fun x y h => ?_⟩⟩
  obtain ⟨T, hTo, hTc, hT⟩ := GDeltaSpace.isGδ _ (isClosed_closure (s := {y}))
  have hy : y ∈ ⋂₀ T := hT ▸ subset_closure rfl
  rw [specializes_iff_mem_closure, hT, mem_sInter]
  intro V hV
  exact h.mem_open (hTo V hV) (hy V hV)

end PiBase
