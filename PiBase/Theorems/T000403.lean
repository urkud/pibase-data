module

public import Mathlib
public import PiBase.Lemmas.PSpace
public import PiBase.Properties.PSpace
public import PiBase.Properties.PseudonormalSpace

/-!
# T000403: Regular ∧ P-space ⇒ Pseudonormal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Regular ∧ P-space ⇒ Pseudonormal -/
@[pibase topology T000403]
theorem pseudonormalSpace_of_regularSpace_of_pSpace (X : Type*) [TopologicalSpace X]
    [RegularSpace X] [PSpace X] :
    PseudonormalSpace X := by
  have hclopen : ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
      ∃ C, IsOpen C ∧ IsClosed C ∧ x ∈ C ∧ C ⊆ U := by
    intro x U hU hxU
    have key : ∀ W : Set X, IsOpen W ∧ x ∈ W →
        ∃ W', (IsOpen W' ∧ x ∈ W') ∧ closure W' ⊆ W := by
      rintro W ⟨hW, hxW⟩
      obtain ⟨W', hW'o, hxW', hW'⟩ := (isCompact_singleton (x := x)).exists_isOpen_closure_subset
        (by rw [nhdsSet_singleton]; exact hW.mem_nhds hxW)
      exact ⟨W', ⟨hW'o, hxW' rfl⟩, hW'⟩
    choose! g hg using key
    set W : ℕ → Set X := fun n ↦ g^[n] U
    have hW : ∀ n, IsOpen (W n) ∧ x ∈ W n := by
      intro n
      induction n with
      | zero => exact ⟨hU, hxU⟩
      | succ n ih =>
        simp only [W, Function.iterate_succ_apply']
        exact (hg _ ih).1
    have hWc : ∀ n, closure (W (n + 1)) ⊆ W n := by
      intro n
      simp only [W, Function.iterate_succ_apply']
      exact (hg _ (hW n)).2
    refine ⟨⋂ n, W n, PSpace.isOpen_iInter _ fun n ↦ (hW n).1, ?_,
      mem_iInter.2 fun n ↦ (hW n).2, iInter_subset _ 0⟩
    refine closure_subset_iff_isClosed.1 (subset_iInter fun n ↦ ?_)
    exact (closure_mono (iInter_subset _ (n + 1))).trans (hWc n)
  refine ⟨fun H U hH _ hU hHU ↦ ?_⟩
  choose! C hCo hCc hxC hCU using fun x (hx : x ∈ H) ↦ hclopen x U hU (hHU hx)
  have hc : IsClosed (⋃ x ∈ H, C x) := PSpace.isClosed_biUnion hH hCc
  refine ⟨⋃ x ∈ H, C x, isOpen_biUnion hCo, fun x hx ↦ mem_biUnion hx (hxC x hx), ?_⟩
  rw [hc.closure_eq]
  exact iUnion₂_subset hCU

end PiBase
