module

public import Mathlib
public import PiBase.Properties.TorontoSpace

/-!
# T000817: Discrete ⇒ Toronto
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Discrete ⇒ Toronto

Proof ported from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T817/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000817]
theorem torontoSpace_of_discreteTopology (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    TorontoSpace X := by
  exact ⟨fun _ h => ⟨⟨(Cardinal.eq.mp h).some, continuous_of_discreteTopology,
    continuous_of_discreteTopology⟩⟩⟩

end PiBase
