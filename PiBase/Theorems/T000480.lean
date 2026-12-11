module

public import Mathlib
public import PiBase.Properties.ContinuumSpace

/-!
# T000480: Compact ∧ Connected ∧ $T_2$ ⇒ Continuum
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Compact ∧ Connected ∧ $T_2$ ⇒ Continuum -/
@[pibase topology T000480]
theorem continuumSpace_of_compactSpace_of_preconnectedSpace_of_t2Space (X : Type*)
    [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X] [T2Space X] :
    ContinuumSpace X :=
  ⟨⟩

end PiBase
