module

public import PiBase.Properties.Common

/-!
# Artinian (P000226)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The open sets satisfy the descending chain condition. -/
@[pibase topology P000226]
class ArtinianSpace (X : Type*) [TopologicalSpace X] : Prop where
  wellFoundedLT : WellFoundedLT (Opens X)

end PiBase
