module

public import PiBase.Properties.Common
public import PiBase.Properties.HasSigmaLocallyFiniteNetwork

/-!
# $\sigma$-space (P000177)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A regular $T_0$ space with a σ-locally finite network. -/
@[pibase topology P000177]
class SigmaSpace (X : Type*) [TopologicalSpace X] : Prop
    extends T3Space X, HasSigmaLocallyFiniteNetwork X

end PiBase
