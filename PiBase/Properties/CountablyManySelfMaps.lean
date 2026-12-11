module

public import PiBase.Properties.Common

/-!
# Countably-many continuous self-maps (P000138)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- There are countably many continuous self-maps. -/
@[pibase topology P000138]
class CountablyManySelfMaps (X : Type*) [TopologicalSpace X] : Prop where
  countable : Countable C(X, X)

end PiBase
