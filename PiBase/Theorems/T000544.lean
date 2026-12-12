module

public import Mathlib
public import PiBase.Properties.MetacompactSpace
public import PiBase.Properties.SubmetacompactSpace

/-!
# T000544: Metacompact ⇒ Submetacompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Metacompact ⇒ Submetacompact -/
@[pibase topology T000544]
theorem submetacompactSpace_of_metacompactSpace (X : Type*) [TopologicalSpace X]
    [MetacompactSpace X] :
    SubmetacompactSpace X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  obtain ⟨𝒱, h𝒱, hr, hpf⟩ := MetacompactSpace.exists_refinement 𝒰 h𝒰
  exact ⟨fun _ ↦ 𝒱, fun _ ↦ ⟨h𝒱, hr⟩, fun x ↦ ⟨0, hpf x⟩⟩

end PiBase
