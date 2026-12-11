module

public import Mathlib

/-!
# T000198: Finite ⇒ Noetherian
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Finite ⇒ Noetherian -/
@[pibase topology T000198]
theorem noetherianSpace_of_finite (X : Type*) [TopologicalSpace X] [Finite X] :
    TopologicalSpace.NoetherianSpace X :=
  inferInstance

end PiBase
