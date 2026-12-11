module

public import Mathlib
public import PiBase.Properties.LocallyNEuclideanSpace
public import PiBase.Properties.TopologicalManifold

/-!
# T000025: Topological $n$-manifold ⇒ Locally $n$-Euclidean
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Topological $n$-manifold ⇒ Locally $n$-Euclidean -/
@[pibase topology T000025]
theorem locallyNEuclideanSpace_of_topologicalManifold (X : Type*) [TopologicalSpace X] [PiBase.TopologicalManifold X] :
    PiBase.LocallyNEuclideanSpace X :=
  inferInstance

end PiBase
