module

public import PiBase.Properties.Common
public import PiBase.Properties.DevelopableSpace

/-!
# Moore space (P000113)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A regular $T_0$ developable space. -/
@[pibase topology P000113]
class MooreSpace (X : Type*) [TopologicalSpace X] : Prop extends T3Space X, DevelopableSpace X

end PiBase
