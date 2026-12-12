module

public import Mathlib

/-!
# T000253: Has multiple points ∧ $T_0$ ⇒ ¬Indiscrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has multiple points ∧ $T_0$ ⇒ ¬Indiscrete -/
@[pibase topology T000253]
theorem not_indiscreteTopology_of_nontrivial_of_t0Space (X : Type*) [TopologicalSpace X]
    [Nontrivial X] [T0Space X] :
    ¬IndiscreteTopology X := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact hxy (Inseparable.all x y).eq

end PiBase
