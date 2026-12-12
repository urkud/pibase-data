module

public import Mathlib
public import PiBase.Properties.HasClosedPoint

/-!
# T000630: $T_1$ ∧ ¬Empty ⇒ Has a closed point
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_1$ ∧ ¬Empty ⇒ Has a closed point -/
@[pibase topology T000630]
theorem hasClosedPoint_of_t1Space_of_not_isEmpty (X : Type*) [TopologicalSpace X] [T1Space X]
    (h : ¬IsEmpty X) :
    HasClosedPoint X := by
  obtain ⟨x⟩ := not_isEmpty_iff.mp h
  exact ⟨x, isClosed_singleton⟩

end PiBase
