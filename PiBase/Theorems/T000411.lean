module

public import Mathlib
public import PiBase.Properties.CardinalityLeContinuum
public import PiBase.Properties.HasCoarserSeparableMetrizableTopology

/-!
# T000411: Discrete ∧ Cardinality $\leq\mathfrak c$ ⇒ Has a coarser separable metrizable topology
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

open Cardinal

/-- Discrete ∧ Cardinality $\leq\mathfrak c$ ⇒ Has a coarser separable metrizable topology -/
@[pibase topology T000411]
theorem hasCoarserSeparableMetrizableTopology_of_discreteTopology_of_cardinalityLeContinuum
    (X : Type*) [TopologicalSpace X] [DiscreteTopology X] [CardinalityLeContinuum X] :
    HasCoarserSeparableMetrizableTopology X := by
  rename_i tX _ _
  have hle : Cardinal.lift.{0} #X ≤ Cardinal.lift.{u_1} #ℝ := by
    rw [Cardinal.mk_real, Cardinal.lift_continuum, ← Cardinal.lift_continuum.{0, u_1},
      Cardinal.lift_le]
    exact CardinalityLeContinuum.le
  obtain ⟨f⟩ := Cardinal.lift_mk_le'.1 hle
  let t' : TopologicalSpace X := TopologicalSpace.induced f inferInstance
  have hemb : @Topology.IsEmbedding X ℝ t' _ f := @Topology.IsEmbedding.mk X ℝ t' _ f ⟨rfl⟩ f.2
  have h2 : @SecondCountableTopology X t' := secondCountableTopology_induced X ℝ f
  refine @HasCoarserSeparableMetrizableTopology.mk X tX ⟨t', ?_, ?_, ?_⟩
  · rw [DiscreteTopology.eq_bot (t := tX)]
    exact bot_le
  · exact @SecondCountableTopology.to_separableSpace X t' h2
  · exact @Topology.IsEmbedding.metrizableSpace X ℝ t' _ _ f hemb

end PiBase
