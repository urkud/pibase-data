module

public import PiBase.Properties.Common

/-!
# Has a coarser separable metrizable topology (P000166)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The topology is finer than some separable metrizable topology. -/
@[pibase topology P000166]
class HasCoarserSeparableMetrizableTopology (X : Type*) [t : TopologicalSpace X] : Prop where
  exists_coarser : ∃ t' : TopologicalSpace X, t ≤ t' ∧ @SeparableSpace X t' ∧
    @MetrizableSpace X t'

end PiBase
