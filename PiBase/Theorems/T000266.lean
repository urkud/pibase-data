module

public import Mathlib
public import PiBase.Properties.LocallyFiniteSpace

/-!
# T000266: Finite ⇒ Locally finite
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Finite ⇒ Locally finite -/
@[pibase topology T000266]
theorem locallyFiniteSpace_of_finite (X : Type*) [TopologicalSpace X] [Finite X] :
    LocallyFiniteSpace X := by
  exact ⟨fun _ => ⟨univ, univ_mem, finite_univ⟩⟩

end PiBase
