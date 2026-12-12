module

public import Mathlib
public import PiBase.Lemmas.Ultrametrizable
public import PiBase.Properties.UltrametrizableSpace
public import PiBase.Properties.UltraparacompactSpace

/-!
# T000772: Metrizable ∧ Ultraparacompact ⇒ Ultrametrizable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Metrizable ∧ Ultraparacompact ⇒ Ultrametrizable -/
@[pibase topology T000772]
theorem ultrametrizableSpace_of_metrizableSpace_of_ultraparacompactSpace (X : Type*)
    [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [UltraparacompactSpace X] :
    UltrametrizableSpace X := by
  have hmt : (TopologicalSpace.metrizableSpaceMetric X).toUniformSpace.toTopologicalSpace =
      ‹TopologicalSpace X› := by with_reducible_and_instances rfl
  obtain ⟨m, hm, hult⟩ := exists_ultrametric_of_ultraparacompact (X := X)
    (TopologicalSpace.metrizableSpaceMetric X) hmt
  exact ⟨⟨m, hm, hult⟩⟩


end PiBase
