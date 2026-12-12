module

public import Mathlib
public import PiBase.Properties.StronglyZeroDimensionalSpace
public import PiBase.Properties.UltranormalSpace

/-!
# T000763: Ultranormal ⇒ Strongly zero-dimensional
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Ultranormal ⇒ Strongly zero-dimensional -/
@[pibase topology T000763]
theorem stronglyZeroDimensionalSpace_of_ultranormalSpace (X : Type*) [TopologicalSpace X]
    [UltranormalSpace X] :
    StronglyZeroDimensionalSpace X := by
  refine ⟨fun f g h => ?_⟩
  exact UltranormalSpace.exists_clopen _ _ (isClosed_singleton.preimage f.continuous)
    (isClosed_singleton.preimage g.continuous) h


end PiBase
