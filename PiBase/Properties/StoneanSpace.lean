module

public import PiBase.Properties.Common

/-!
# Stonean (P000119)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A compact Hausdorff extremally disconnected space. -/
@[pibase topology P000119]
class StoneanSpace (X : Type*) [TopologicalSpace X] : Prop
    extends CompactSpace X, T2Space X, ExtremallyDisconnected X

end PiBase
