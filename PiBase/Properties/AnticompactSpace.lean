module

public import PiBase.Properties.Common

/-!
# Anticompact (P000136)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every compact set is finite. -/
@[pibase topology P000136]
class AnticompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  finite_of_isCompact : ∀ K : Set X, IsCompact K → K.Finite

end PiBase
