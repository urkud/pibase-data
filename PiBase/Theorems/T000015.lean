module

public import Mathlib
public import PiBase.Properties.CountablyParacompactSpace

/-!
# T000015: Paracompact ⇒ Countably paracompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Paracompact ⇒ Countably paracompact -/
@[pibase topology T000015]
theorem countablyParacompactSpace_of_paracompactSpace (X : Type*) [TopologicalSpace X]
    [ParacompactSpace X] :
    CountablyParacompactSpace X := by
  refine ⟨fun 𝒰 h𝒰 _ ↦ ?_⟩
  obtain ⟨β, t, hto, htc, hlf, hts⟩ := ParacompactSpace.locallyFinite_refinement 𝒰
    ((↑) : 𝒰 → Set X) (fun U ↦ h𝒰.1 U U.2) (by rw [← sUnion_eq_iUnion, h𝒰.2])
  refine ⟨range t, ⟨forall_mem_range.2 hto, by rwa [sUnion_range]⟩, ?_, hlf.on_range⟩
  rintro _ ⟨b, rfl⟩
  obtain ⟨U, hU⟩ := hts b
  exact ⟨U, U.2, hU⟩

end PiBase
