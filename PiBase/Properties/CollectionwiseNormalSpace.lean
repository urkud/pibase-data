module

public import PiBase.Properties.Common

/-!
# Collectionwise normal (P000088)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase

universe u

/-- Every discrete family of closed sets has a disjoint open expansion.

The index type lives in the universe of `X`; this is not a restriction, since a discrete family
has at most `#X` nonempty members. -/
@[pibase topology P000088]
class CollectionwiseNormalSpace (X : Type u) [TopologicalSpace X] : Prop where
  exists_disjoint : ∀ (ι : Type u) (F : ι → Set X), (∀ i, IsClosed (F i)) → IsDiscreteFamily F →
    ∃ U : ι → Set X, (∀ i, IsOpen (U i) ∧ F i ⊆ U i) ∧ Pairwise fun i j ↦ Disjoint (U i) (U j)

end PiBase
