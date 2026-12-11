module

public import Mathlib

/-!
# T000101: $T_1$ ∧ Completely normal ⇒ $T_5$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_1$ ∧ Completely normal ⇒ $T_5$ -/
@[pibase topology T000101]
theorem t5Space_of_t1Space_of_completelyNormalSpace (X : Type*) [TopologicalSpace X] [T1Space X]
    [CompletelyNormalSpace X] :
    T5Space X :=
  ⟨⟩

end PiBase
