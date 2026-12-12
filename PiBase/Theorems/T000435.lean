module

public import Mathlib
public import PiBase.Properties.K3Space
public import PiBase.Properties.LocallyHausdorffSpace

/-!
# T000435: Locally Hausdorff ∧ Locally compact ⇒ $k_3$-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally Hausdorff ∧ Locally compact ⇒ $k_3$-space -/
@[pibase topology T000435]
theorem k3Space_of_locallyHausdorffSpace_of_locallyCompactSpace (X : Type*) [TopologicalSpace X]
    [LocallyHausdorffSpace X] [LocallyCompactSpace X] :
    K3Space X := by
  refine ⟨IsCoherentWith.of_nhds fun x ↦ ?_⟩
  obtain ⟨U, hU, hT2⟩ := LocallyHausdorffSpace.exists_nhds x
  obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds hU
  exact ⟨K, ⟨hKc, (Topology.IsEmbedding.inclusion hKU).t2Space⟩, hK⟩

end PiBase
