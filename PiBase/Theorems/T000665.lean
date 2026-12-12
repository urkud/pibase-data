module

public import Mathlib
public import PiBase.Properties.CollectionwiseNormalSpace
public import PiBase.Lemmas.Collectionwise
public import PiBase.Properties.HereditarilyCollectionwiseNormalSpace

/-!
# T000665: Hereditarily collectionwise normal ⇒ Collectionwise normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hereditarily collectionwise normal ⇒ Collectionwise normal -/
@[pibase topology T000665]
theorem collectionwiseNormalSpace_of_hereditarilyCollectionwiseNormalSpace (X : Type*)
    [TopologicalSpace X] [HereditarilyCollectionwiseNormalSpace X] :
    CollectionwiseNormalSpace X := by
  have := HereditarilyCollectionwiseNormalSpace.collectionwiseNormal (X := X) Set.univ
  have := CollectionwiseNormalSpace.of_homeomorph (Homeomorph.Set.univ X)
    (X := (Set.univ : Set X))
  exact this

end PiBase
