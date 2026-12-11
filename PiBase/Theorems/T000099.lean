module

public import Mathlib

/-!
# T000099: $T_1$ ∧ Normal ⇒ $T_4$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_1$ ∧ Normal ⇒ $T_4$ -/
@[pibase topology T000099]
theorem t4Space_of_t1Space_of_normalSpace (X : Type*) [TopologicalSpace X] [T1Space X]
    [NormalSpace X] :
    T4Space X :=
  inferInstance

end PiBase
