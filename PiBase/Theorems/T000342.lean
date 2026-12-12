module

public import Mathlib
public import PiBase.Properties.StronglyParacompactSpace
public import PiBase.Properties.UltraparacompactSpace

/-!
# T000342: Ultraparacompact ⇒ Strongly paracompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Ultraparacompact ⇒ Strongly paracompact -/
@[pibase topology T000342]
theorem stronglyParacompactSpace_of_ultraparacompactSpace (X : Type*) [TopologicalSpace X]
    [UltraparacompactSpace X] :
    StronglyParacompactSpace X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  obtain ⟨𝒱, h𝒱, hr, hd⟩ := UltraparacompactSpace.exists_refinement 𝒰 h𝒰
  refine ⟨𝒱, h𝒱, hr, fun V hV ↦ (finite_singleton V).subset ?_⟩
  rintro W ⟨hW, hVW⟩
  by_contra hne
  exact (Set.disjoint_iff_inter_eq_empty.1 (hd hV hW (Ne.symm hne))) ▸ hVW |>.ne_empty rfl

end PiBase
