module

public import Mathlib
public import PiBase.Properties.HasCofiniteTopology

/-!
# T000779: Has a cofinite topology ⇒ $T_1$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a cofinite topology ⇒ $T_1$

Proof adapted from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T779/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000779]
theorem t1Space_of_hasCofiniteTopology (X : Type*) [TopologicalSpace X] [HasCofiniteTopology X] :
    T1Space X := by
  have h := HasCofiniteTopology.eq_cofinite (X := X)
  refine ⟨fun x => ?_⟩
  rw [← isOpen_compl_iff, h]
  intro _
  simp

end PiBase
