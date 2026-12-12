module

public import Mathlib
public import PiBase.Properties.PseudonormalSpace

/-!
# T000401: Normal ⇒ Pseudonormal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Normal ⇒ Pseudonormal -/
@[pibase topology T000401]
theorem pseudonormalSpace_of_normalSpace (X : Type*) [TopologicalSpace X] [NormalSpace X] :
    PseudonormalSpace X :=
  ⟨fun _ _ _ hH hU hHU ↦ normal_exists_closure_subset hH hU hHU⟩

end PiBase
