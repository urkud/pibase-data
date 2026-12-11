module

public import PiBase.Properties.Common

/-!
# Exhaustible by compacts (P000025)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A space that is σ-compact and weakly locally compact. -/
@[pibase topology P000025]
class ExhaustibleByCompacts (X : Type*) [TopologicalSpace X] : Prop
    extends SigmaCompactSpace X, WeaklyLocallyCompactSpace X

end PiBase
