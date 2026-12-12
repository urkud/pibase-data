module

public import Mathlib
public import PiBase.Properties.HasPartitionTopology

/-!
# T000466: Alexandrov ∧ $R_0$ ⇒ Partition topology
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Alexandrov ∧ $R_0$ ⇒ Partition topology -/
@[pibase topology T000466]
theorem hasPartitionTopology_of_alexandrovDiscrete_of_r0Space (X : Type*) [TopologicalSpace X]
    [AlexandrovDiscrete X] [R0Space X] :
    HasPartitionTopology X := by
  refine ⟨fun U hU ↦ ?_⟩
  have : U = ⋃ y ∈ U, closure {y} := by
    refine Subset.antisymm (fun y hy ↦ mem_biUnion hy (subset_closure rfl)) ?_
    refine iUnion₂_subset fun y hy x hx ↦ ?_
    rw [← specializes_iff_mem_closure] at hx
    exact hx.symm.mem_open hU hy
  rw [this]
  exact isClosed_iUnion₂ fun _ _ ↦ isClosed_closure

end PiBase
