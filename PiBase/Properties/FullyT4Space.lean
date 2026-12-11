module

public import PiBase.Properties.Common
public import PiBase.Properties.FullyNormalSpace

/-!
# Fully $T_4$ (P000035)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A space that is $T_1$ and fully normal. -/
@[pibase topology P000035]
class FullyT4Space (X : Type*) [TopologicalSpace X] : Prop extends T1Space X, FullyNormalSpace X

end PiBase
