module

public import PiBase.Properties.Common

/-!
# Density $\leq\mathfrak c$ (P000209)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase

/-- There is a dense set of cardinality at most `𝔠`. -/
@[pibase topology P000209]
class DensityLeContinuum (X : Type*) [TopologicalSpace X] : Prop where
  exists_dense : ∃ D : Set X, Dense D ∧ #D ≤ 𝔠

end PiBase
