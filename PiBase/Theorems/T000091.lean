module

public import Mathlib
public import PiBase.Properties.UltraconnectedSpace

/-!
# T000091: Hyperconnected ∧ Normal ⇒ Ultraconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hyperconnected ∧ Normal ⇒ Ultraconnected -/
@[pibase topology T000091]
theorem ultraconnectedSpace_of_preirreducibleSpace_of_normalSpace (X : Type*) [TopologicalSpace X]
    [PreirreducibleSpace X] [NormalSpace X] :
    UltraconnectedSpace X := by
  refine ⟨fun A B hA hB hAn hBn ↦ ?_⟩
  by_contra h
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
    normal_separation hA hB (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h))
  obtain ⟨x, -, hxU, hxV⟩ := PreirreducibleSpace.isPreirreducible_univ U V hU hV
    (by simpa using hAn.mono hAU) (by simpa using hBn.mono hBV)
  exact hUV.ne_of_mem hxU hxV rfl


end PiBase
