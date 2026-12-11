module

public import Mathlib
public import PiBase.Properties.CountablyMetacompactSpace
public import PiBase.Properties.CountablyParacompactSpace

/-!
# T000018: Countably paracompact ⇒ Countably metacompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countably paracompact ⇒ Countably metacompact -/
@[pibase topology T000018]
theorem countablyMetacompactSpace_of_countablyParacompactSpace (X : Type*) [TopologicalSpace X]
    [CountablyParacompactSpace X] :
    CountablyMetacompactSpace X := by
  refine ⟨fun 𝒰 h𝒰 hc ↦ ?_⟩
  obtain ⟨𝒱, h𝒱, hr, hlf⟩ := CountablyParacompactSpace.exists_refinement 𝒰 h𝒰 hc
  refine ⟨𝒱, h𝒱, hr, fun x ↦ ?_⟩
  have := (hlf.point_finite x).image ((↑) : 𝒱 → Set X)
  refine this.subset fun V ⟨hV, hxV⟩ ↦ ⟨⟨V, hV⟩, hxV, rfl⟩

end PiBase
