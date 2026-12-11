module

public import PiBase.Properties.Common

/-!
# Biconnected (P000044)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A connected space that cannot be partitioned into two connected sets with at least two
points each. -/
@[pibase topology P000044]
class BiconnectedSpace (X : Type*) [TopologicalSpace X] : Prop extends PreconnectedSpace X where
  not_partition : ∀ A B : Set X, Disjoint A B → A ∪ B = univ → IsPreconnected A →
    IsPreconnected B → A.Nontrivial → B.Nontrivial → False

end PiBase
