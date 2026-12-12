module

public import Mathlib
public import PiBase.Properties.HemicompactSpace

/-!
# T000237: Hemicompact ⇒ $\sigma$-compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hemicompact ⇒ $\sigma$-compact -/
@[pibase topology T000237]
theorem sigmaCompactSpace_of_hemicompactSpace (X : Type*) [TopologicalSpace X]
    [HemicompactSpace X] :
    SigmaCompactSpace X := by
  obtain ⟨K, hK, hsub⟩ := HemicompactSpace.exists_seq (X := X)
  refine ⟨⟨K, hK, eq_univ_of_forall fun x ↦ ?_⟩⟩
  obtain ⟨n, hn⟩ := hsub {x} isCompact_singleton
  exact mem_iUnion.2 ⟨n, hn rfl⟩

end PiBase
