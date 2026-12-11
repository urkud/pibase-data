module

public import Mathlib
public import PiBase.Properties.MetacompactSpace

/-!
# T000014: Paracompact ⇒ Metacompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Paracompact ⇒ Metacompact -/
@[pibase topology T000014]
theorem metacompactSpace_of_paracompactSpace (X : Type*) [TopologicalSpace X] [ParacompactSpace X] :
    MetacompactSpace X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  obtain ⟨β, t, hto, htc, hlf, hts⟩ := ParacompactSpace.locallyFinite_refinement 𝒰
    ((↑) : 𝒰 → Set X) (fun U ↦ h𝒰.1 U U.2) (by rw [← sUnion_eq_iUnion, h𝒰.2])
  refine ⟨range t, ⟨forall_mem_range.2 hto, by rwa [sUnion_range]⟩, ?_, fun x ↦ ?_⟩
  · rintro _ ⟨b, rfl⟩
    obtain ⟨U, hU⟩ := hts b
    exact ⟨U, U.2, hU⟩
  · refine ((hlf.point_finite x).image t).subset ?_
    rintro _ ⟨⟨b, rfl⟩, hx⟩
    exact ⟨b, hx, rfl⟩

end PiBase
