module

public import PiBase.Properties.Common
public import PiBase.Properties.HasSigmaLocallyFiniteKNetwork

/-!
# $\aleph$-space (P000178)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A regular $T_0$ space with a σ-locally finite $k$-network. -/
@[pibase topology P000178]
class AlephSpace (X : Type*) [TopologicalSpace X] : Prop
    extends T3Space X, HasSigmaLocallyFiniteKNetwork X

end PiBase
