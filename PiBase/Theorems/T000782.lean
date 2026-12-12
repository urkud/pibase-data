module

public import Mathlib
public import PiBase.Properties.HasCofiniteTopology

/-!
# T000782: Discrete ∧ Finite ⇒ Has a cofinite topology
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Discrete ∧ Finite ⇒ Has a cofinite topology

Proof adapted from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T782/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000782]
theorem hasCofiniteTopology_of_discreteTopology_of_finite (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] [Finite X] :
    HasCofiniteTopology X := by
  refine ⟨?_⟩
  ext s
  change _ ↔ (s.Nonempty → sᶜ.Finite)
  exact ⟨fun _ _ => (sᶜ).toFinite, fun _ => isOpen_discrete s⟩

end PiBase
