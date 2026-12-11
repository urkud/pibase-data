module

public import PiBase.Properties.Common
public import PiBase.Properties.HasCountableKNetwork

/-!
# $\aleph_0$-space (P000179)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A regular $T_0$ space with a countable $k$-network. -/
@[pibase topology P000179]
class AlephZeroSpace (X : Type*) [TopologicalSpace X] : Prop
    extends T3Space X, HasCountableKNetwork X

end PiBase
