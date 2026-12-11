module

public import PiBase.Properties.Common

/-!
# Sober (P000073)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every nonempty irreducible closed set has a unique generic point. -/
@[pibase topology P000073]
class SoberSpace (X : Type*) [TopologicalSpace X] : Prop extends QuasiSober X, T0Space X

end PiBase
