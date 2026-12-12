module

public import Mathlib
public import PiBase.Properties.Alpha2Space
public import PiBase.Properties.Alpha3Space

/-!
# T000735: $\alpha_2$ ⇒ $\alpha_3$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $\alpha_2$ ⇒ $\alpha_3$

Proof ported from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T735/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000735]
theorem alpha3Space_of_alpha2Space (X : Type*) [TopologicalSpace X] [Alpha2Space X] :
    Alpha3Space X := by
  refine ⟨fun x S hS ↦ ?_⟩
  obtain ⟨T, hT, hc, hf⟩ := Alpha2Space.exists_set x S hS
  exact ⟨T, hT, hc, by simpa [hf] using Set.infinite_univ⟩

end PiBase
