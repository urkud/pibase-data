module

public import Mathlib
public import PiBase.Properties.HasDispersionPoint

/-!
# T000041: Has a dispersion point ⇒ ¬Empty
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a dispersion point ⇒ ¬Empty -/
@[pibase topology T000041]
theorem not_isEmpty_of_hasDispersionPoint (X : Type*) [TopologicalSpace X] [HasDispersionPoint X] :
    ¬IsEmpty X := by
  obtain ⟨p, -⟩ := HasDispersionPoint.exists_dispersionPoint (X := X)
  exact fun h ↦ h.false p

end PiBase
