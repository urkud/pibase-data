module

public import Mathlib
public import PiBase.Properties.SigmaSpace

/-!
# T000084: $\sigma$-space ⇒ $T_3$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $\sigma$-space ⇒ $T_3$ -/
@[pibase topology T000084]
theorem t3Space_of_sigmaSpace (X : Type*) [TopologicalSpace X] [PiBase.SigmaSpace X] :
    T3Space X :=
  inferInstance

end PiBase
