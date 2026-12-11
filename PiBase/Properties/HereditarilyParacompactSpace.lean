module

public import PiBase.Properties.Common

/-!
# Hereditarily paracompact (P000216)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every subspace is paracompact. -/
@[pibase topology P000216]
class HereditarilyParacompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  paracompact : ∀ S : Set X, ParacompactSpace S

end PiBase
