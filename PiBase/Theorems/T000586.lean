module

public import Mathlib
public import PiBase.Properties.MetaLindelofSpace
public import PiBase.Properties.MetacompactSpace

/-!
# T000586: Metacompact ⇒ Meta-Lindelöf
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Metacompact ⇒ Meta-Lindelöf -/
@[pibase topology T000586]
theorem metaLindelofSpace_of_metacompactSpace (X : Type*) [TopologicalSpace X]
    [MetacompactSpace X] :
    MetaLindelofSpace X := by
  refine ⟨fun 𝒰 h ↦ ?_⟩
  obtain ⟨𝒱, h1, h2, h3⟩ := MetacompactSpace.exists_refinement 𝒰 h
  exact ⟨𝒱, h1, h2, fun x ↦ (h3 x).countable⟩

end PiBase
