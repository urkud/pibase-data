module

public import Mathlib

/-!
# T000584: Contractible ⇒ ¬Empty
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Contractible ⇒ ¬Empty -/
@[pibase topology T000584]
theorem not_isEmpty_of_contractibleSpace (X : Type*) [TopologicalSpace X] [ContractibleSpace X] :
    ¬IsEmpty X := by
  intro h
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  exact h.false (e.symm ())

end PiBase
