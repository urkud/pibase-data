module

public import Mathlib
public import PiBase.Properties.HasPartitionTopology

/-!
# T000448: Indiscrete ⇒ Partition topology
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Indiscrete ⇒ Partition topology -/
@[pibase topology T000448]
theorem hasPartitionTopology_of_indiscreteTopology (X : Type*) [TopologicalSpace X]
    [IndiscreteTopology X] :
    HasPartitionTopology X := by
  refine ⟨fun U hU ↦ ?_⟩
  rcases (IndiscreteTopology.isOpen_iff U).1 hU with rfl | rfl <;> simp

end PiBase
