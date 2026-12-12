module

public import Mathlib
public import PiBase.Properties.FullyNormalSpace
public import PiBase.Properties.UltraparacompactSpace

/-!
# T000681: Ultraparacompact ⇒ Fully normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Ultraparacompact ⇒ Fully normal -/
@[pibase topology T000681]
theorem fullyNormalSpace_of_ultraparacompactSpace (X : Type*) [TopologicalSpace X]
    [UltraparacompactSpace X] :
    FullyNormalSpace X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  obtain ⟨𝒱, h𝒱, href, hdisj⟩ := UltraparacompactSpace.exists_refinement 𝒰 h𝒰
  refine ⟨𝒱, h𝒱, fun V hV ↦ ?_⟩
  obtain ⟨U, hU, hVU⟩ := href V hV
  refine ⟨U, hU, ?_⟩
  rintro x ⟨W, ⟨hW, hWV⟩, hxW⟩
  have : W = V := by
    by_contra hne
    exact Set.disjoint_iff_inter_eq_empty.1 (hdisj hW hV hne) |>.subset
      ⟨hWV.some_mem.1, hWV.some_mem.2⟩ |>.elim
  subst this
  exact hVU hxW

end PiBase
