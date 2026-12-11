module

public import PiBase.Properties.Common

/-!
# Ultrametrizable (P000220)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The topology is induced by an ultrametric. -/
@[pibase topology P000220]
class UltrametrizableSpace (X : Type*) [t : TopologicalSpace X] : Prop where
  exists_metric : ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = t ∧
    ∀ x y z : X, dist x z ≤ max (dist x y) (dist y z)

end PiBase
