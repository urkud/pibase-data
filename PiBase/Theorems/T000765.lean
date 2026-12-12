module

public import Mathlib
public import PiBase.Properties.UltranormalSpace

/-!
# T000765: Ultranormal ⇒ Normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Ultranormal ⇒ Normal

Proof ported from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T765/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000765]
theorem normalSpace_of_ultranormalSpace (X : Type*) [TopologicalSpace X] [UltranormalSpace X] :
    NormalSpace X := by
  refine ⟨fun s t hs ht hd => ?_⟩
  obtain ⟨U, V, hU, hV, hsU, htV, hUV⟩ := UltranormalSpace.exists_clopen s t hs ht hd
  refine ⟨U, Uᶜ, hU.isOpen, hU.compl.isOpen, hsU, fun x hx => ?_, disjoint_compl_right⟩
  exact Set.disjoint_left.mp hUV.symm (htV hx)

end PiBase
