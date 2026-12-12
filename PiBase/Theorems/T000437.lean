module

public import Mathlib
public import PiBase.Properties.LocallyNEuclideanSpace

/-!
# T000437: Discrete ⇒ Locally $n$-Euclidean
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Discrete ⇒ Locally $n$-Euclidean -/
@[pibase topology T000437]
theorem locallyNEuclideanSpace_of_discreteTopology (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] :
    LocallyNEuclideanSpace X := by
  have : Unique (univ : Set (Fin 0 → ℝ)) :=
    ⟨⟨⟨0, trivial⟩⟩, fun _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  refine ⟨0, fun x ↦ ⟨{x}, univ, by simp, isOpen_univ, ⟨Homeomorph.homeomorphOfUnique _ _⟩⟩⟩

end PiBase
