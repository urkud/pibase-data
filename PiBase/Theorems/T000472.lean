module

public import Mathlib
public import PiBase.Properties.EmbedsInWGroup
public import PiBase.Lemmas.WSpace

/-!
# T000472: Separable ∧ Metrizable ⇒ Embeds in a topological $W$-group
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

universe u

/-- Separable ∧ Metrizable ⇒ Embeds in a topological $W$-group -/
@[pibase topology T000472]
theorem embedsInWGroup_of_separableSpace_of_metrizableSpace (X : Type u) [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.MetrizableSpace X] :
    EmbedsInWGroup X := by
  let := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨g, hg⟩ := exists_embedding_l_infty X
  have hW : WSpace (Multiplicative (BoundedContinuousFunction ℕ ℝ)) :=
    @WSpace.of_firstCountableTopology _ _
      (inferInstanceAs (FirstCountableTopology (BoundedContinuousFunction ℕ ℝ)))
  let e := Homeomorph.ulift.{u} (X := Multiplicative (BoundedContinuousFunction ℕ ℝ))
  refine ⟨⟨ULift.{u} (Multiplicative (BoundedContinuousFunction ℕ ℝ)), inferInstance,
    ⟨inferInstance, inferInstance⟩, WSpace.of_isInducing e.isInducing,
    fun x ↦ ULift.up (Multiplicative.ofAdd (g x)), ?_⟩⟩
  exact e.symm.isEmbedding.comp hg

end PiBase
