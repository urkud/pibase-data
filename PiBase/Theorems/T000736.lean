module

public import Mathlib
public import PiBase.Properties.Alpha3Space
public import PiBase.Properties.Alpha4Space

/-!
# T000736: $\alpha_3$ ⇒ $\alpha_4$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $\alpha_3$ ⇒ $\alpha_4$

Proof ported from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T736/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000736]
theorem alpha4Space_of_alpha3Space (X : Type*) [TopologicalSpace X] [Alpha3Space X] :
    Alpha4Space X := by
  refine ⟨fun x S hS ↦ ?_⟩
  obtain ⟨T, hT, hc, hf⟩ := Alpha3Space.exists_set x S hS
  exact ⟨T, hT, hc, hf.mono fun n hn ↦ Set.Infinite.nonempty (s := T ∩ S n) hn⟩

end PiBase
