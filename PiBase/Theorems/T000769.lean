module

public import Mathlib
public import PiBase.Properties.UltraconnectedSpace
public import PiBase.Properties.UltranormalSpace

/-!
# T000769: Connected ∧ Ultranormal ⇒ Ultraconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Connected ∧ Ultranormal ⇒ Ultraconnected -/
@[pibase topology T000769]
theorem ultraconnectedSpace_of_preconnectedSpace_of_ultranormalSpace (X : Type*)
    [TopologicalSpace X] [PreconnectedSpace X] [UltranormalSpace X] :
    UltraconnectedSpace X := by
  refine ⟨fun A B hA hB hAn hBn => ?_⟩
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
    UltranormalSpace.exists_clopen A B hA hB (Set.disjoint_iff_inter_eq_empty.2 h)
  obtain ⟨a, ha⟩ := hAn
  obtain ⟨b, hb⟩ := hBn
  rcases isClopen_iff.1 hU with rfl | rfl
  · exact hAU ha
  · exact Set.disjoint_left.1 hUV (Set.mem_univ b) (hBV hb)


end PiBase
