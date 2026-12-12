module

public import Mathlib
public import PiBase.Properties.SemiregularSpace
public import PiBase.Properties.ZeroDimensionalSpace

/-!
# T000393: Extremally disconnected ∧ Semiregular ⇒ Zero dimensional
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Extremally disconnected ∧ Semiregular ⇒ Zero dimensional -/
@[pibase topology T000393]
theorem zeroDimensionalSpace_of_extremallyDisconnected_of_semiregularSpace (X : Type*)
    [TopologicalSpace X] [ExtremallyDisconnected X] [SemiregularSpace X] :
    ZeroDimensionalSpace X := by
  obtain ⟨B, hB, hBreg⟩ := SemiregularSpace.exists_basis (X := X)
  refine ⟨hB.of_isOpen_of_subset (fun U hU ↦ hU.isOpen) fun O hO ↦ ?_⟩
  have h := hBreg O hO
  rw [(ExtremallyDisconnected.open_closure O (hB.isOpen hO)).interior_eq] at h
  exact ⟨h ▸ isClosed_closure, hB.isOpen hO⟩

end PiBase
