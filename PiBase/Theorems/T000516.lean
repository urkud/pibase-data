module

public import Mathlib

/-!
# T000516: Second countable ∧ $T_3$ ⇒ Metrizable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Second countable ∧ $T_3$ ⇒ Metrizable -/
@[pibase topology T000516]
theorem metrizableSpace_of_secondCountableTopology_of_t3Space (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] [T3Space X] :
    TopologicalSpace.MetrizableSpace X := by
  infer_instance

end PiBase
