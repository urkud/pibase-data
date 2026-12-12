module

public import Mathlib
public import PiBase.Properties.HasGenericPoint
public import PiBase.Properties.HasIsolatedPoint

/-!
# T000597: Hyperconnected ∧ Has an isolated point ⇒ Has a generic point
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hyperconnected ∧ Has an isolated point ⇒ Has a generic point -/
@[pibase topology T000597]
theorem hasGenericPoint_of_preirreducibleSpace_of_hasIsolatedPoint (X : Type*)
    [TopologicalSpace X] [PreirreducibleSpace X] [HasIsolatedPoint X] :
    HasGenericPoint X := by
  obtain ⟨x, hx⟩ := HasIsolatedPoint.exists_isOpen (X := X)
  refine ⟨x, ?_⟩
  show closure {x} = univ
  rw [← dense_iff_closure_eq, dense_iff_inter_open]
  intro U hU hne
  obtain ⟨y, hy⟩ := hne
  have : IsPreirreducible (univ : Set X) := PreirreducibleSpace.isPreirreducible_univ
  obtain ⟨z, -, hzU, hzx⟩ := this U {x} hU hx ⟨y, mem_univ _, hy⟩ ⟨x, mem_univ _, rfl⟩
  exact ⟨z, hzU, hzx⟩

end PiBase
