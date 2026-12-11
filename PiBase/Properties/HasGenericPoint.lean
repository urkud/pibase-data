module

public import PiBase.Properties.Common

/-!
# Has a generic point (P000201)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Some point is dense. -/
@[pibase topology P000201]
class HasGenericPoint (X : Type*) [TopologicalSpace X] : Prop where
  exists_genericPoint : ∃ p : X, IsGenericPoint p univ

end PiBase
