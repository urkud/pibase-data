module

public import Mathlib
public import PiBase.Properties.UltraconnectedSpace
public import PiBase.Properties.UltranormalSpace

/-!
# T000087: Ultraconnected ⇒ Ultranormal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Ultraconnected ⇒ Ultranormal -/
@[pibase topology T000087]
theorem ultranormalSpace_of_ultraconnectedSpace (X : Type*) [TopologicalSpace X]
    [UltraconnectedSpace X] :
    UltranormalSpace X := by
  refine ⟨fun A B hA hB hAB ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hA'
  · exact ⟨∅, univ, isClopen_empty, isClopen_univ, subset_rfl, subset_univ _, (empty_disjoint _)⟩
  rcases B.eq_empty_or_nonempty with rfl | hB'
  · exact ⟨univ, ∅, isClopen_univ, isClopen_empty, subset_univ _, subset_rfl,
      (disjoint_empty _)⟩
  obtain ⟨x, hxA, hxB⟩ := UltraconnectedSpace.inter_nonempty A B hA hB hA' hB'
  exact absurd hAB (not_disjoint_iff.2 ⟨x, hxA, hxB⟩)

end PiBase
