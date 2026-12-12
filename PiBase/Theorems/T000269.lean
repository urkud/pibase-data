module

public import Mathlib
public import PiBase.Properties.ZeroDimensionalSpace

/-!
# T000269: Weakly locally compact ∧ $T_2$ ∧ Totally disconnected ⇒ Zero dimensional
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Weakly locally compact ∧ $T_2$ ∧ Totally disconnected ⇒ Zero dimensional -/
@[pibase topology T000269]
theorem zeroDimensionalSpace_of_weaklyLocallyCompactSpace_of_t2Space_of_totallyDisconnectedSpace
    (X : Type*) [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] :
    ZeroDimensionalSpace X := by
  exact ⟨zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.1 inferInstance⟩

end PiBase
