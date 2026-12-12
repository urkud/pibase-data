module

public import Mathlib
public import PiBase.Properties.HasPartitionTopology

/-!
# T000659: Noetherian ∧ $R_1$ ⇒ Partition topology
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Noetherian ∧ $R_1$ ⇒ Partition topology -/
@[pibase topology T000659]
theorem hasPartitionTopology_of_noetherianSpace_of_r1Space (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] [R1Space X] :
    HasPartitionTopology X := by
  refine ⟨fun U hU ↦ ?_⟩
  rw [← closure_subset_iff_isClosed]
  intro x hx
  obtain ⟨y, hy, hxy⟩ := (NoetherianSpace.isCompact U).mem_closure_iff_exists_inseparable.1 hx
  exact (hxy.mem_open_iff hU).1 hy

end PiBase
