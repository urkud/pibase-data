module

public import Mathlib
public import PiBase.Properties.LocallyPseudoMetrizableSpace

/-!
# T000330: Locally pseudometrizable ⇒ $R_0$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally pseudometrizable ⇒ $R_0$ -/
@[pibase topology T000330]
theorem r0Space_of_locallyPseudoMetrizableSpace (X : Type*) [TopologicalSpace X]
    [LocallyPseudoMetrizableSpace X] :
    R0Space X := by
  refine ⟨⟨fun x y hxy ↦ ?_⟩⟩
  obtain ⟨U, hU, hpm⟩ := LocallyPseudoMetrizableSpace.exists_nhds y
  have hxU : x ∈ U := mem_of_mem_nhds (hxy hU)
  have hyU : y ∈ U := mem_of_mem_nhds hU
  have h : (⟨x, hxU⟩ : U) ⤳ ⟨y, hyU⟩ := by rwa [subtype_specializes_iff]
  exact h.symm.map continuous_subtypeVal

end PiBase
