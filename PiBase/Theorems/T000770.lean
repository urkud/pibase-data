module

public import Mathlib
public import PiBase.Properties.UltrametrizableSpace

/-!
# T000770: Ultrametrizable ⇒ Metrizable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Ultrametrizable ⇒ Metrizable

Proof ported from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T770/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000770]
theorem metrizableSpace_of_ultrametrizableSpace (X : Type*) [TopologicalSpace X]
    [UltrametrizableSpace X] :
    TopologicalSpace.MetrizableSpace X := by
  obtain ⟨m, rfl, -⟩ := UltrametrizableSpace.exists_metric (X := X)
  infer_instance

end PiBase
