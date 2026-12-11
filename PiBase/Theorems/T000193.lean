module

public import Mathlib
public import PiBase.Properties.LocallyHausdorffSpace

/-!
# T000193: $T_2$ ⇒ Locally Hausdorff
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_2$ ⇒ Locally Hausdorff -/
@[pibase topology T000193]
theorem locallyHausdorffSpace_of_t2Space (X : Type*) [TopologicalSpace X] [T2Space X] :
    LocallyHausdorffSpace X :=
  ⟨fun _ ↦ ⟨univ, univ_mem, inferInstance⟩⟩

end PiBase
