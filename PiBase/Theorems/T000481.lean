module

public import Mathlib
public import PiBase.Properties.ContinuumSpace

/-!
# T000481: Continuum ⇒ $T_2$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Continuum ⇒ $T_2$ -/
@[pibase topology T000481]
theorem t2Space_of_continuumSpace (X : Type*) [TopologicalSpace X] [PiBase.ContinuumSpace X] :
    T2Space X :=
  inferInstance

end PiBase
