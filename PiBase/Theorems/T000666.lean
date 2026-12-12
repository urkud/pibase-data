module

public import Mathlib
public import PiBase.Properties.HereditarilyCollectionwiseNormalSpace
public import PiBase.Theorems.T000213

/-!
# T000666: Hereditarily collectionwise normal ⇒ Completely normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hereditarily collectionwise normal ⇒ Completely normal -/
@[pibase topology T000666]
theorem completelyNormalSpace_of_hereditarilyCollectionwiseNormalSpace (X : Type*)
    [TopologicalSpace X] [HereditarilyCollectionwiseNormalSpace X] :
    CompletelyNormalSpace X := by
  rw [completelyNormalSpace_iff_forall_isOpen_normalSpace]
  intro S _
  have := HereditarilyCollectionwiseNormalSpace.collectionwiseNormal (X := X) S
  exact normalSpace_of_collectionwiseNormalSpace S

end PiBase
