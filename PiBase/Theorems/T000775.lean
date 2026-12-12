module

public import Mathlib
public import PiBase.Lemmas.HalfSpace
public import PiBase.Properties.LocallyNEuclideanHalfSpace
public import PiBase.Properties.LocallyNEuclideanSpace

/-!
# T000775: Locally $n$-Euclidean ⇒ Locally an $n$-Euclidean half-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally $n$-Euclidean ⇒ Locally an $n$-Euclidean half-space -/
@[pibase topology T000775]
theorem locallyNEuclideanHalfSpace_of_locallyNEuclideanSpace (X : Type*) [TopologicalSpace X]
    [LocallyNEuclideanSpace X] :
    LocallyNEuclideanHalfSpace X := by
  obtain ⟨n, h⟩ := LocallyNEuclideanSpace.exists_dim (X := X)
  refine ⟨⟨n, fun x => ?_⟩⟩
  obtain ⟨U, V, hU, hV, ⟨e⟩⟩ := h x
  obtain ⟨W, hW, ⟨e'⟩⟩ := exists_isOpen_halfSpace_homeomorph n V hV
  exact ⟨U, W, hU, hW, ⟨e.trans e'⟩⟩


end PiBase
