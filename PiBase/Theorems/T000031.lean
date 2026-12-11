module

public import Mathlib
public import PiBase.Properties.LocallyNEuclideanSpace
public import PiBase.Properties.TopologicalManifold

/-!
# T000031: Locally $n$-Euclidean ∧ $T_2$ ∧ Second countable ⇒ Topological $n$-manifold
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally $n$-Euclidean ∧ $T_2$ ∧ Second countable ⇒ Topological $n$-manifold -/
@[pibase topology T000031]
theorem topologicalManifold_of_locallyNEuclideanSpace_of_t2Space_of_secondCountableTopology
    (X : Type*) [TopologicalSpace X] [LocallyNEuclideanSpace X] [T2Space X]
    [SecondCountableTopology X] :
    TopologicalManifold X :=
  ⟨⟩

end PiBase
