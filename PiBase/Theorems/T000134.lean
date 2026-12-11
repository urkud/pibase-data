module

public import Mathlib
public import PiBase.Properties.MeagerSpace

/-!
# T000134: Baire ∧ ¬Empty ⇒ ¬Meager
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Baire ∧ ¬Empty ⇒ ¬Meager -/
@[pibase topology T000134]
theorem not_meagerSpace_of_baireSpace_of_not_isEmpty (X : Type*) [TopologicalSpace X]
    [BaireSpace X] (h : ¬IsEmpty X) :
    ¬MeagerSpace X := by
  intro hM
  have := dense_of_mem_residual (X := X) (by simpa [IsMeagre] using hM.isMeagre_univ)
  rw [Dense, closure_empty] at this
  exact h ⟨fun x ↦ this x⟩


end PiBase
