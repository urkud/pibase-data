module

public import Mathlib
public import PiBase.Properties.DoorSpace
public import PiBase.Properties.HasClosedPoint

/-!
# T000649: Door ∧ ¬Empty ⇒ Has a closed point
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Door ∧ ¬Empty ⇒ Has a closed point -/
@[pibase topology T000649]
theorem hasClosedPoint_of_doorSpace_of_not_isEmpty (X : Type*) [TopologicalSpace X] [DoorSpace X]
    (h : ¬IsEmpty X) :
    HasClosedPoint X := by
  by_contra hc
  have hopen : ∀ x : X, IsOpen {x} := fun x ↦ by
    rcases DoorSpace.isOpen_or_isClosed ({x} : Set X) with h | h
    · exact h
    · exact absurd ⟨⟨x, h⟩⟩ hc
  have : DiscreteTopology X := discreteTopology_iff_isOpen_singleton.2 hopen
  obtain ⟨x⟩ := not_isEmpty_iff.1 h
  exact hc ⟨⟨x, isClosed_discrete _⟩⟩

end PiBase
