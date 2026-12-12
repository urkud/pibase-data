module

public import Mathlib
public import PiBase.Properties.HasPartitionTopology

/-!
# T000468: Partition topology ∧ Connected ⇒ Indiscrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Partition topology ∧ Connected ⇒ Indiscrete -/
@[pibase topology T000468]
theorem indiscreteTopology_of_hasPartitionTopology_of_preconnectedSpace (X : Type*)
    [TopologicalSpace X] [HasPartitionTopology X] [PreconnectedSpace X] :
    IndiscreteTopology X := by
  refine IndiscreteTopology.of_forall_inseparable fun x y ↦ ?_
  refine inseparable_iff_forall_isOpen.2 fun U hU ↦ ?_
  rcases isClopen_iff.1 ⟨HasPartitionTopology.isClosed_of_isOpen U hU, hU⟩ with rfl | rfl <;>
    simp

end PiBase
