module

public import PiBase.Properties.Common

/-!
# Toronto (P000219)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase

/-- Every subspace of the same cardinality as `X` is homeomorphic to `X`. -/
@[pibase topology P000219]
class TorontoSpace (X : Type*) [TopologicalSpace X] : Prop where
  nonempty_homeomorph : ∀ Y : Set X, #Y = #X → Nonempty (Y ≃ₜ X)

end PiBase
