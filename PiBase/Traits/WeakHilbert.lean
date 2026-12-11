module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.WeakHilbert

/-!
# Traits of `WeakHilbert` (S000021)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.WeakHilbert

/-- S000021 has P000003. -/
@[pibase_trait]
theorem t2Space : T2Space WeakHilbert :=
  inferInstance

end PiBase.WeakHilbert
