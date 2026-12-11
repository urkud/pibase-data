module

public import Mathlib
public import PiBase.Properties.ArtinianSpace

/-!
# T000825: Finite ⇒ Artinian
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Finite ⇒ Artinian -/
@[pibase topology T000825]
theorem artinianSpace_of_finite (X : Type*) [TopologicalSpace X] [Finite X] :
    ArtinianSpace X :=
  ⟨inferInstance⟩

end PiBase
