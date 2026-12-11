module

public import Mathlib
public import PiBase.Properties.TopologicalManifoldWithBoundary

/-!
# T000333: Topological $n$-manifold with boundary ⇒ $T_2$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Topological $n$-manifold with boundary ⇒ $T_2$ -/
@[pibase topology T000333]
theorem t2Space_of_topologicalManifoldWithBoundary (X : Type*) [TopologicalSpace X] [PiBase.TopologicalManifoldWithBoundary X] :
    T2Space X :=
  inferInstance

end PiBase
