module

public import PiBase.Properties.Common

/-!
# Has a group topology (P000087)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- `X` is homeomorphic to a topological group, i.e., it carries a group structure with
continuous operations. -/
@[pibase topology P000087]
class HasGroupTopology (X : Type*) [TopologicalSpace X] : Prop where
  exists_group : ∃ _ : Group X, IsTopologicalGroup X

end PiBase
