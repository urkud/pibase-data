module

public import Mathlib
public import PiBase.Properties.BasicallyDisconnectedSpace

/-!
# T000694: Basically disconnected ∧ Perfectly normal ⇒ Extremally disconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Basically disconnected ∧ Perfectly normal ⇒ Extremally disconnected -/
@[pibase topology T000694]
theorem extremallyDisconnected_of_basicallyDisconnectedSpace_of_perfectlyNormalSpace (X : Type*)
    [TopologicalSpace X] [BasicallyDisconnectedSpace X] [PerfectlyNormalSpace X] :
    ExtremallyDisconnected X := by
  refine ⟨fun U hU ↦ ?_⟩
  obtain ⟨f, hf, hf01⟩ :=
    perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.1 ‹PerfectlyNormalSpace X› Uᶜ
      hU.isClosed_compl
  have : U = {x | 0 < f x} := by
    ext x
    have h1 : x ∈ Uᶜ ↔ f x = 0 := by rw [hf]; rfl
    have h2 := (hf01 x).1
    simp only [mem_compl_iff] at h1
    simp only [mem_ofPred_eq]
    constructor
    · intro hx
      exact lt_of_le_of_ne h2 fun h ↦ h1.2 h.symm hx
    · intro hx
      by_contra hxU
      exact hx.ne' (h1.1 hxU)
  rw [this]
  exact BasicallyDisconnectedSpace.isOpen_closure f

end PiBase
