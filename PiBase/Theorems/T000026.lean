module

public import Mathlib
public import PiBase.Properties.ExhaustibleByCompacts

/-!
# T000026: $T_2$ ∧ Exhaustible by compacts ⇒ $T_4$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_2$ ∧ Exhaustible by compacts ⇒ $T_4$ -/
@[pibase topology T000026]
theorem t4Space_of_t2Space_of_exhaustibleByCompacts (X : Type*) [TopologicalSpace X] [T2Space X] [PiBase.ExhaustibleByCompacts X] :
    T4Space X :=
  inferInstance

end PiBase
