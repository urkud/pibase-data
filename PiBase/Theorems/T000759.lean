module

public import Mathlib
public import PiBase.Properties.LocallyNEuclideanSpace
public import PiBase.Properties.LocallyOneEuclideanSpace

/-!
# T000759: Locally $1$-Euclidean ⇒ Locally $n$-Euclidean
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally $1$-Euclidean ⇒ Locally $n$-Euclidean

Proof adapted from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T759/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000759]
theorem locallyNEuclideanSpace_of_locallyOneEuclideanSpace (X : Type*) [TopologicalSpace X]
    [LocallyOneEuclideanSpace X] :
    LocallyNEuclideanSpace X := by
  refine ⟨⟨1, fun x => ?_⟩⟩
  obtain ⟨U, hU, ⟨e⟩⟩ := LocallyOneEuclideanSpace.exists_nhds x
  exact ⟨U, Set.univ, hU, isOpen_univ,
    ⟨e.trans ((Homeomorph.funUnique (Fin 1) ℝ).symm.trans (Homeomorph.Set.univ _).symm)⟩⟩

end PiBase
