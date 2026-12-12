module

public import Mathlib
public import PiBase.Properties.HasCountableSpread
public import PiBase.Theorems.T000661
public import PiBase.Properties.HereditarilyCollectionwiseNormalSpace

/-!
# T000663: Has countable spread ∧ Completely normal ⇒ Hereditarily collectionwise normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has countable spread ∧ Completely normal ⇒ Hereditarily collectionwise normal -/
@[pibase topology T000663]
theorem hereditarilyCollectionwiseNormalSpace_of_hasCountableSpread_of_completelyNormalSpace
    (X : Type*) [TopologicalSpace X] [HasCountableSpread X] [CompletelyNormalSpace X] :
    HereditarilyCollectionwiseNormalSpace X := by
  refine ⟨fun S ↦ ?_⟩
  have : HasCountableSpread S := by
    refine ⟨fun D hD ↦ ?_⟩
    let h : D → X := fun d ↦ d.1.1
    have hemb : Topology.IsEmbedding h :=
      Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
    have h2 : DiscreteTopology (range h) :=
      hemb.toHomeomorph.symm.isEmbedding.discreteTopology
    have hc := HasCountableSpread.countable _ h2
    have : Countable D := by
      have := Set.countable_coe_iff.2 hc
      exact (Function.Injective.codRestrict (s := range h) (fun i ↦ mem_range_self i)
        hemb.injective).countable
    exact Set.countable_coe_iff.1 this
  exact collectionwiseNormalSpace_of_hasCountableSpread_of_normalSpace S

end PiBase
