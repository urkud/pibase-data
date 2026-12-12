module

public import Mathlib
public import PiBase.Properties.HasPartitionTopology

/-!
# T000467: Partition topology ⇒ Alexandrov
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Partition topology ⇒ Alexandrov -/
@[pibase topology T000467]
theorem alexandrovDiscrete_of_hasPartitionTopology (X : Type*) [TopologicalSpace X]
    [HasPartitionTopology X] :
    AlexandrovDiscrete X := by
  refine ⟨fun S hS ↦ ?_⟩
  rw [← isClosed_compl_iff, compl_sInter]
  refine HasPartitionTopology.isClosed_of_isOpen _ (isOpen_sUnion ?_)
  rintro _ ⟨s, hs, rfl⟩
  exact (HasPartitionTopology.isClosed_of_isOpen s (hS s hs)).isOpen_compl

end PiBase
