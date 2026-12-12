module

public import Mathlib
public import PiBase.Properties.PseudonormalSpace

/-!
# T000402: $T_1$ ∧ Pseudonormal ⇒ Regular
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_1$ ∧ Pseudonormal ⇒ Regular -/
@[pibase topology T000402]
theorem regularSpace_of_t1Space_of_pseudonormalSpace (X : Type*) [TopologicalSpace X] [T1Space X]
    [PseudonormalSpace X] :
    RegularSpace X := by
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun x s hs ↦ ?_
  obtain ⟨V, hVo, hxV, hVs⟩ := PseudonormalSpace.exists_open {x} (interior s)
    (countable_singleton x) isClosed_singleton isOpen_interior
    (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 hs))
  exact ⟨closure V, mem_of_superset (hVo.mem_nhds (hxV rfl)) subset_closure, isClosed_closure,
    hVs.trans interior_subset⟩

end PiBase
