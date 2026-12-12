module

public import Mathlib
public import PiBase.Lemmas.Ultrametric
public import PiBase.Properties.UltrametrizableSpace
public import PiBase.Properties.UltraparacompactSpace

/-!
# T000771: Ultrametrizable ⇒ Ultraparacompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Ultrametrizable ⇒ Ultraparacompact -/
@[pibase topology T000771]
theorem ultraparacompactSpace_of_ultrametrizableSpace (X : Type*) [TopologicalSpace X]
    [UltrametrizableSpace X] :
    UltraparacompactSpace X := by
  obtain ⟨m, hm, hult⟩ := UltrametrizableSpace.exists_metric (X := X)
  subst hm
  exact ⟨fun 𝒰 h => ultrametric_exists_partition_refinement hult 𝒰 h⟩


end PiBase
