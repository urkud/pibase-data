module

public import Mathlib
public import PiBase.Properties.Alpha15Space
public import PiBase.Properties.Alpha1Space

/-!
# T000733: $\alpha_1$ ⇒ $\alpha_{1.5}$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $\alpha_1$ ⇒ $\alpha_{1.5}$

Proof ported from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T733/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000733]
theorem alpha15Space_of_alpha1Space (X : Type*) [TopologicalSpace X] [Alpha1Space X] :
    Alpha15Space X := by
  refine ⟨fun x S hS hd ↦ ?_⟩
  obtain ⟨T, hT, hc, hf⟩ := Alpha1Space.exists_set x S hS
  exact ⟨T, hT, hc, by simpa [hf] using Set.infinite_univ⟩

end PiBase
