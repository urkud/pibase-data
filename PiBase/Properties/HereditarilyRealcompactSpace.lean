module

public import PiBase.Properties.Common
public import PiBase.Properties.RealcompactSpace

/-!
# Hereditarily realcompact (P000215)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

universe u

/-- Every subspace is realcompact. -/
@[pibase topology P000215]
class HereditarilyRealcompactSpace (X : Type u) [TopologicalSpace X] : Prop where
  realcompact : ∀ S : Set X, RealcompactSpace S

end PiBase
