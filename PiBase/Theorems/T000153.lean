module

public import Mathlib

/-!
# T000153: $T_1$ ∧ Perfectly normal ⇒ $T_6$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_1$ ∧ Perfectly normal ⇒ $T_6$ -/
@[pibase topology T000153]
theorem t6Space_of_t1Space_of_perfectlyNormalSpace (X : Type*) [TopologicalSpace X] [T1Space X]
    [PerfectlyNormalSpace X] :
    T6Space X :=
  ⟨⟩

end PiBase
