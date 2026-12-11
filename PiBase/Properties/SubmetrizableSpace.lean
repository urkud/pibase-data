module

public import PiBase.Properties.Common

/-!
# Submetrizable (P000112)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The topology is finer than some metrizable topology. -/
@[pibase topology P000112]
class SubmetrizableSpace (X : Type*) [t : TopologicalSpace X] : Prop where
  exists_coarser : ∃ t' : TopologicalSpace X, t ≤ t' ∧ @MetrizableSpace X t'

end PiBase
