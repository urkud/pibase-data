module

public import Mathlib
public import PiBase.Lemmas.HalfSpace
public import PiBase.Properties.LocallyEuclideanHalfSpace
public import PiBase.Properties.LocallyEuclideanSpace

/-!
# T000774: Locally Euclidean ⇒ Locally a Euclidean half-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally Euclidean ⇒ Locally a Euclidean half-space -/
@[pibase topology T000774]
theorem locallyEuclideanHalfSpace_of_locallyEuclideanSpace (X : Type*) [TopologicalSpace X]
    [LocallyEuclideanSpace X] :
    LocallyEuclideanHalfSpace X := by
  refine ⟨fun x => ?_⟩
  obtain ⟨n, U, V, hU, hV, ⟨e⟩⟩ := LocallyEuclideanSpace.exists_nhds x
  obtain ⟨W, hW, ⟨e'⟩⟩ := exists_isOpen_halfSpace_homeomorph n V hV
  exact ⟨n, U, W, hU, hW, ⟨e.trans e'⟩⟩


end PiBase
