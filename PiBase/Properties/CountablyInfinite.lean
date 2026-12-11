module

public import PiBase.Properties.Common

/-!
# Countably infinite (P000181)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The space is countably infinite. -/
@[pibase topology P000181]
class CountablyInfinite (X : Type*) [TopologicalSpace X] : Prop extends Countable X, Infinite X

end PiBase
