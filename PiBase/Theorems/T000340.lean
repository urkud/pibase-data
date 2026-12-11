module

public import Mathlib
public import PiBase.Properties.TopologicalManifoldWithBoundary

/-!
# T000340: Topological $n$-manifold with boundary ⇒ Second countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Topological $n$-manifold with boundary ⇒ Second countable -/
@[pibase topology T000340]
theorem secondCountableTopology_of_topologicalManifoldWithBoundary (X : Type*) [TopologicalSpace X] [PiBase.TopologicalManifoldWithBoundary X] :
    SecondCountableTopology X :=
  inferInstance

end PiBase
