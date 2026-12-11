module

public import Mathlib
public import PiBase.Properties.LocallyNEuclideanHalfSpace
public import PiBase.Properties.TopologicalManifoldWithBoundary

/-!
# T000290: Topological $n$-manifold with boundary ⇒ Locally an $n$-Euclidean half-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Topological $n$-manifold with boundary ⇒ Locally an $n$-Euclidean half-space -/
@[pibase topology T000290]
theorem locallyNEuclideanHalfSpace_of_topologicalManifoldWithBoundary (X : Type*) [TopologicalSpace X] [PiBase.TopologicalManifoldWithBoundary X] :
    PiBase.LocallyNEuclideanHalfSpace X :=
  inferInstance

end PiBase
