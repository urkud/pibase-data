module

public import PiBase.Properties.Common

/-!
# US (P000099)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every convergent sequence has exactly one limit. -/
@[pibase topology P000099]
class USSpace (X : Type*) [TopologicalSpace X] : Prop where
  eq_of_tendsto : ∀ (u : ℕ → X) (x y : X), Tendsto u atTop (𝓝 x) → Tendsto u atTop (𝓝 y) →
    x = y

end PiBase
