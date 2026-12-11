module

public import PiBase.Properties.Common

/-!
# Sequentially discrete (P000167)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every convergent sequence is eventually constant. -/
@[pibase topology P000167]
class SequentiallyDiscreteSpace (X : Type*) [TopologicalSpace X] : Prop where
  eventually_eq : ∀ (u : ℕ → X) (x : X), Tendsto u atTop (𝓝 x) → ∃ y, ∀ᶠ n in atTop, u n = y

end PiBase
