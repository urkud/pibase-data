module

public import PiBase.Properties.Common
public import PiBase.Properties.LocallyNEuclideanHalfSpace

/-!
# Topological $n$-manifold with boundary (P000237)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A locally `n`-Euclidean-half-space second countable Hausdorff space. -/
@[pibase topology P000237]
class TopologicalManifoldWithBoundary (X : Type*) [TopologicalSpace X] : Prop
    extends LocallyNEuclideanHalfSpace X, T2Space X, SecondCountableTopology X

end PiBase
