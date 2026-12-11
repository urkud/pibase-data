module

public import PiBase.Properties.Common

/-!
# Has a real TVS topology (P000238)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- `X` is homeomorphic to a real topological vector space. -/
@[pibase topology P000238]
class HasRealTVSTopology (X : Type*) [TopologicalSpace X] : Prop where
  exists_module : ∃ (_ : AddCommGroup X) (_ : Module ℝ X), ContinuousAdd X ∧ ContinuousSMul ℝ X

end PiBase
