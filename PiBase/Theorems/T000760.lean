module

public import Mathlib
public import PiBase.Lemmas.Orderable
public import PiBase.Properties.LocallyEuclideanHalfLine
public import PiBase.Properties.LocallyOrderableSpace

/-!
# T000760: Locally a Euclidean half-line ⇒ Locally orderable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally a Euclidean half-line ⇒ Locally orderable -/
@[pibase topology T000760]
theorem locallyOrderableSpace_of_locallyEuclideanHalfLine (X : Type*) [TopologicalSpace X]
    [LocallyEuclideanHalfLine X] :
    LocallyOrderableSpace X := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hU, ⟨e⟩⟩ := LocallyEuclideanHalfLine.exists_nhds x
  refine ⟨U, hU, ?_⟩
  have : OrderableSpace (Ici (0 : ℝ)) := ⟨⟨inferInstance, inferInstance⟩⟩
  exact orderableSpace_of_homeomorph e.symm


end PiBase
