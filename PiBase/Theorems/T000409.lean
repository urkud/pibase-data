module

public import Mathlib
public import PiBase.Properties.HasCoarserSeparableMetrizableTopology
public import PiBase.Properties.SubmetrizableSpace

/-!
# T000409: Separable ∧ Submetrizable ⇒ Has a coarser separable metrizable topology
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Separable ∧ Submetrizable ⇒ Has a coarser separable metrizable topology -/
@[pibase topology T000409]
theorem hasCoarserSeparableMetrizableTopology_of_separableSpace_of_submetrizableSpace (X : Type*)
    [TopologicalSpace X] [TopologicalSpace.SeparableSpace X] [SubmetrizableSpace X] :
    HasCoarserSeparableMetrizableTopology X := by
  rename_i tX _ _
  obtain ⟨D, hDc, hDd⟩ := @exists_countable_dense X tX _
  obtain ⟨t', ht, hm⟩ := SubmetrizableSpace.exists_coarser (X := X)
  refine @HasCoarserSeparableMetrizableTopology.mk X tX ⟨t', ht, ⟨D, hDc, ?_⟩, hm⟩
  rw [@dense_iff_inter_open X t']
  intro U hU hne
  exact (@dense_iff_inter_open X tX D).1 hDd U (ht _ hU) hne

end PiBase
