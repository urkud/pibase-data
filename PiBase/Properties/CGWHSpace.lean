module

public import PiBase.Properties.Common
public import PiBase.Properties.WeakHausdorffSpace

/-!
# CGWH (P000148)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

universe u

/-- A compactly generated ($k_2$) weak Hausdorff space. -/
@[pibase topology P000148]
class CGWHSpace (X : Type u) [TopologicalSpace X] : Prop
    extends CompactlyGeneratedSpace X, WeakHausdorffSpace X

end PiBase
