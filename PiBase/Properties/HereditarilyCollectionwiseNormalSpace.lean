module

public import PiBase.Properties.Common
public import PiBase.Properties.CollectionwiseNormalSpace

/-!
# Hereditarily collectionwise normal (P000108)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

universe u

/-- Every subspace is collectionwise normal. -/
@[pibase topology P000108]
class HereditarilyCollectionwiseNormalSpace (X : Type u) [TopologicalSpace X] : Prop where
  collectionwiseNormal : ∀ S : Set X, CollectionwiseNormalSpace S

end PiBase
