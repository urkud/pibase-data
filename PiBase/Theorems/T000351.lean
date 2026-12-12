module

public import Mathlib
public import PiBase.Properties.PSpace
public import PiBase.Properties.ZeroDimensionalSpace

/-!
# T000351: Regular ∧ P-space ⇒ Zero dimensional
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Regular ∧ P-space ⇒ Zero dimensional -/
@[pibase topology T000351]
theorem zeroDimensionalSpace_of_regularSpace_of_pSpace (X : Type*) [TopologicalSpace X]
    [RegularSpace X] [PSpace X] :
    ZeroDimensionalSpace X := by
  have key : ∀ (x : X) (V : Set X), IsOpen V → x ∈ V →
      ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ closure W ⊆ V := fun x V hV hxV ↦ by
    obtain ⟨K, ⟨hK, hKc⟩, hKV⟩ := (closed_nhds_basis x).mem_iff.1 (hV.mem_nhds hxV)
    exact ⟨interior K, isOpen_interior, mem_interior_iff_mem_nhds.2 hK,
      (closure_minimal interior_subset hKc).trans hKV⟩
  choose W hWo hxW hWV using key
  refine ⟨isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.isOpen) fun x U hxU hU ↦ ?_⟩
  let V : ℕ → {V : Set X // IsOpen V ∧ x ∈ V} := fun n ↦ Nat.rec ⟨U, hU, hxU⟩
    (fun _ V ↦ ⟨W x V.1 V.2.1 V.2.2, hWo _ _ _ _, hxW _ _ _ _⟩) n
  have hsucc : ∀ n, closure (V (n + 1)).1 ⊆ (V n).1 := fun n ↦ hWV _ _ _ _
  refine ⟨⋂ n, (V n).1, ⟨?_, PSpace.isOpen_iInter _ fun n ↦ (V n).2.1⟩,
    mem_iInter.2 fun n ↦ (V n).2.2, iInter_subset _ 0⟩
  have : ⋂ n, (V n).1 = ⋂ n, closure (V (n + 1)).1 := by
    refine Subset.antisymm (subset_iInter fun n ↦ (iInter_subset _ (n + 1)).trans
      subset_closure) (subset_iInter fun n ↦ (iInter_subset _ n).trans (hsucc n))
  rw [this]
  exact isClosed_iInter fun _ ↦ isClosed_closure

end PiBase
