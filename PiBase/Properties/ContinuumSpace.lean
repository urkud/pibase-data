module

public import PiBase.Properties.Common

/-!
# Continuum (P000188)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A compact connected Hausdorff space (π-Base considers the empty space connected). -/
@[pibase topology P000188]
class ContinuumSpace (X : Type*) [TopologicalSpace X] : Prop
    extends T2Space X, CompactSpace X, PreconnectedSpace X

end PiBase
