module

public import PiBase.Properties.Common

/-!
# Semi-Hausdorff (P000169)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- For distinct `x`, `y`, there is a regular open neighborhood of `x` missing `y`. -/
@[pibase topology P000169]
class SemiHausdorffSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_regularOpen : ∀ x y : X, x ≠ y →
    ∃ U, IsOpen U ∧ interior (closure U) = U ∧ x ∈ U ∧ y ∉ U

end PiBase
