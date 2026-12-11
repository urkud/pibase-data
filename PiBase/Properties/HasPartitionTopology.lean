module

public import PiBase.Properties.Common

/-!
# Partition topology (P000185)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every open set is closed (equivalently, there is a base that is a partition of `X`). -/
@[pibase topology P000185]
class HasPartitionTopology (X : Type*) [TopologicalSpace X] : Prop where
  isClosed_of_isOpen : ∀ U : Set X, IsOpen U → IsClosed U

end PiBase
