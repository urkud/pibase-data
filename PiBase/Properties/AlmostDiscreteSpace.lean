module

public import PiBase.Properties.Common

/-!
# Almost discrete (P000203)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- All points except one are isolated, and the remaining point is not. -/
@[pibase topology P000203]
class AlmostDiscreteSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_point : ∃ p : X, ¬IsOpen {p} ∧ ∀ x ≠ p, IsOpen {x}

end PiBase
