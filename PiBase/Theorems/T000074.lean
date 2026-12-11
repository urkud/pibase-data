module

public import Mathlib

/-!
# T000074: Countable ⇒ $\\sigma$-compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countable ⇒ $\\sigma$-compact -/
@[pibase topology T000074]
theorem sigmaCompactSpace_of_countable (X : Type*) [TopologicalSpace X] [Countable X] :
    SigmaCompactSpace X :=
  ⟨iUnion_of_singleton X ▸
    isSigmaCompact_iUnion_of_isCompact (fun x : X ↦ {x}) fun _ ↦ isCompact_singleton⟩

end PiBase
