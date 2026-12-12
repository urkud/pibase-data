module

public import Mathlib
public import PiBase.Lemmas.PSpace
public import PiBase.Properties.GDeltaSpace
public import PiBase.Properties.HasPartitionTopology
public import PiBase.Properties.PSpace

/-!
# T000515: $G_\delta$ space ∧ P-space ⇒ Partition topology
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $G_\delta$ space ∧ P-space ⇒ Partition topology -/
@[pibase topology T000515]
theorem hasPartitionTopology_of_gDeltaSpace_of_pSpace (X : Type*) [TopologicalSpace X]
    [GDeltaSpace X] [PSpace X] :
    HasPartitionTopology X := by
  have hcl : ∀ F : Set X, IsClosed F → IsOpen F := fun F hF ↦ by
    obtain ⟨T, hTo, hTc, hT⟩ := GDeltaSpace.isGδ F hF
    rw [hT]
    exact PSpace.isOpen_sInter hTc hTo
  exact ⟨fun U hU ↦ isOpen_compl_iff.1 (hcl _ hU.isClosed_compl)⟩

end PiBase
