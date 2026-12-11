module

public import PiBase.Properties.Common
public import PiBase.Properties.LocallyNEuclideanSpace

/-!
# Topological $n$-manifold (P000124)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A locally `n`-Euclidean second countable Hausdorff space. -/
@[pibase topology P000124]
class TopologicalManifold (X : Type*) [TopologicalSpace X] : Prop
    extends LocallyNEuclideanSpace X, T2Space X, SecondCountableTopology X

end PiBase
