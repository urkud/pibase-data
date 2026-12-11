module

public import Mathlib
public import PiBase.Properties.DoorSpace

/-!
# T000144: Discrete ⇒ Door
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Discrete ⇒ Door -/
@[pibase topology T000144]
theorem doorSpace_of_discreteTopology (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    DoorSpace X :=
  ⟨fun s ↦ .inl (isOpen_discrete s)⟩

end PiBase
