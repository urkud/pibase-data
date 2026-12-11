module

public import Mathlib
public import PiBase.Properties.FullyNormalSpace
public import PiBase.Properties.FullyT4Space

/-!
# T000105: $T_1$ ∧ Fully normal ⇒ Fully $T_4$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_1$ ∧ Fully normal ⇒ Fully $T_4$ -/
@[pibase topology T000105]
theorem fullyT4Space_of_t1Space_of_fullyNormalSpace (X : Type*) [TopologicalSpace X] [T1Space X]
    [FullyNormalSpace X] :
    FullyT4Space X :=
  ⟨⟩

end PiBase
