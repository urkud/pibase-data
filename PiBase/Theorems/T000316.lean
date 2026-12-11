module

public import Mathlib
public import PiBase.Properties.LocallyNEuclideanHalfSpace
public import PiBase.Properties.TopologicalManifoldWithBoundary

/-!
# T000316: Locally an $n$-Euclidean half-space ∧ $T_2$ ∧ Second countable ⇒ Topological $n$-manifold
  with boundary
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally an $n$-Euclidean half-space ∧ $T_2$ ∧ Second countable ⇒ Topological $n$-manifold with
boundary -/
@[pibase topology T000316]
theorem topologicalManifoldWithBoundary_of_locallyNEuclideanHalfSpace_of_t2Space_of_secondCountableTopology
    (X : Type*) [TopologicalSpace X] [LocallyNEuclideanHalfSpace X] [T2Space X]
    [SecondCountableTopology X] :
    TopologicalManifoldWithBoundary X :=
  ⟨⟩

end PiBase
