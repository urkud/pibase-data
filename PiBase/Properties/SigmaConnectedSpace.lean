module

public import PiBase.Properties.Common

/-!
# $\sigma$-connected (P000189)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The space cannot be partitioned into more than one and at most countably many nonempty
closed sets. -/
@[pibase topology P000189]
class SigmaConnectedSpace (X : Type*) [TopologicalSpace X] : Prop where
  subsingleton : ∀ F : ℕ → Set X, (∀ n, IsClosed (F n)) →
    (Pairwise fun i j ↦ Disjoint (F i) (F j)) → ⋃ n, F n = univ → {n | (F n).Nonempty}.Subsingleton

end PiBase
