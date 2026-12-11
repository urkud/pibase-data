module

public import PiBase.Properties.Common

/-!
# Has a discrete closed subset of size $\mathfrak c$ (P000227)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase

/-- There is a closed discrete set of cardinality `𝔠`. -/
@[pibase topology P000227]
class HasClosedDiscreteSubsetOfSizeContinuum (X : Type*) [TopologicalSpace X] : Prop where
  exists_set : ∃ D : Set X, IsClosed D ∧ DiscreteTopology D ∧ #D = 𝔠

end PiBase
