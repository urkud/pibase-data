module

public import Mathlib
public import PiBase.Properties.Alpha1Space
public import PiBase.Properties.AnticompactSpace
public import PiBase.Lemmas.ConvergesTo

/-!
# T000785: Anticompact ⇒ $\alpha_1$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Anticompact ⇒ $\alpha_1$ -/
@[pibase topology T000785]
theorem alpha1Space_of_anticompactSpace (X : Type*) [TopologicalSpace X] [AnticompactSpace X] :
    Alpha1Space X := by
  refine ⟨fun x S hS => ?_⟩
  exfalso
  obtain ⟨u, hu, ht⟩ := (hS 0).exists_injective_tendsto
  have hK := ht.isCompact_insert_range
  exact (Set.infinite_range_of_injective hu)
    ((AnticompactSpace.finite_of_isCompact _ hK).subset (subset_insert _ _))

end PiBase
