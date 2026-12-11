module

public import Mathlib
public import PiBase.Properties.HasOpenPathComponents
public import PiBase.Properties.PrepathConnectedSpace

/-!
# T000095: Connected ∧ Has open path components ⇒ Path connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Connected ∧ Has open path components ⇒ Path connected -/
@[pibase topology T000095]
theorem prepathConnectedSpace_of_preconnectedSpace_of_hasOpenPathComponents (X : Type*)
    [TopologicalSpace X] [PreconnectedSpace X] [HasOpenPathComponents X] :
    PrepathConnectedSpace X := by
  have hcl : ∀ x : X, IsClosed (pathComponent x) := by
    intro x
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy ↦ ?_)
    refine mem_of_superset ((HasOpenPathComponents.isOpen_pathComponent y).mem_nhds
      (mem_pathComponent_self y)) fun z hz hzx ↦ hy ?_
    exact (pathComponent_congr hzx).symm ▸ (pathComponent_congr hz) ▸ mem_pathComponent_self y
  refine ⟨fun x y ↦ ?_⟩
  have := (isClopen_iff.1 ⟨hcl x, HasOpenPathComponents.isOpen_pathComponent x⟩).resolve_left
    (ne_empty_iff_nonempty.2 ⟨x, mem_pathComponent_self x⟩)
  exact (this ▸ mem_univ y : y ∈ pathComponent x)


end PiBase
