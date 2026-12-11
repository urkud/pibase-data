module

public import Mathlib
public import PiBase.Properties.PrepathConnectedSpace
public import PiBase.Properties.TotallyPathDisconnectedSpace

/-!
# T000088: Path connected ∧ Has multiple points ⇒ ¬Totally path disconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Path connected ∧ Has multiple points ⇒ ¬Totally path disconnected -/
@[pibase topology T000088]
theorem not_totallyPathDisconnectedSpace_of_prepathConnectedSpace_of_nontrivial (X : Type*)
    [TopologicalSpace X] [PrepathConnectedSpace X] [Nontrivial X] :
    ¬TotallyPathDisconnectedSpace X := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨γ⟩ := PrepathConnectedSpace.joined x y
  exact hxy (by simpa using h.eq γ.toContinuousMap 0 1)

end PiBase
