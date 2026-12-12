module

public import Mathlib
public import PiBase.Properties.MetaLindelofSpace
public import PiBase.Properties.ParaLindelofSpace

/-!
# T000655: Para-Lindelöf ⇒ Meta-Lindelöf
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Para-Lindelöf ⇒ Meta-Lindelöf -/
@[pibase topology T000655]
theorem metaLindelofSpace_of_paraLindelofSpace (X : Type*) [TopologicalSpace X]
    [ParaLindelofSpace X] :
    MetaLindelofSpace X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  obtain ⟨𝒱, h1, h2, h3⟩ := ParaLindelofSpace.exists_refinement 𝒰 h𝒰
  refine ⟨𝒱, h1, h2, fun x ↦ ?_⟩
  obtain ⟨U, hU, hc⟩ := h3 x
  refine hc.mono ?_
  rintro V ⟨hV, hx⟩
  exact ⟨hV, x, hx, mem_of_mem_nhds hU⟩

end PiBase
