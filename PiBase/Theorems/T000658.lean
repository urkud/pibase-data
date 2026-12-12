module

public import Mathlib
public import PiBase.Properties.HasPartitionTopology

/-!
# T000658: Compact ∧ Partition topology ⇒ Noetherian
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Compact ∧ Partition topology ⇒ Noetherian -/
@[pibase topology T000658]
theorem noetherianSpace_of_compactSpace_of_hasPartitionTopology (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [HasPartitionTopology X] :
    TopologicalSpace.NoetherianSpace X := by
  rw [noetherianSpace_iff_opens]
  intro U
  exact (HasPartitionTopology.isClosed_of_isOpen _ U.2).isCompact

end PiBase
