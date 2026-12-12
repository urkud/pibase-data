module

public import Mathlib
public import PiBase.Properties.AlmostDiscreteSpace
public import PiBase.Properties.MonotonicallyNormalSpace

/-!
# T000674: Almost discrete ∧ $T_1$ ⇒ Monotonically normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Almost discrete ∧ $T_1$ ⇒ Monotonically normal -/
@[pibase topology T000674]
theorem monotonicallyNormalSpace_of_almostDiscreteSpace_of_t1Space (X : Type*)
    [TopologicalSpace X] [AlmostDiscreteSpace X] [T1Space X] :
    MonotonicallyNormalSpace X := by
  obtain ⟨p, -, hp⟩ := AlmostDiscreteSpace.exists_point (X := X)
  have hopen : ∀ S : Set X, p ∉ S → IsOpen S := by
    intro S hS
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    exact ⟨{x}, by simpa using hx, hp x (fun h ↦ hS (h ▸ hx)), rfl⟩
  have hT2 : T2Space X := by
    have key : ∀ x y : X, x ≠ p → x ≠ y →
        ∃ u v : Set X, IsOpen u ∧ IsOpen v ∧ x ∈ u ∧ y ∈ v ∧ Disjoint u v := by
      intro x y hx hxy
      refine ⟨{x}, {x}ᶜ, hp x hx, isClosed_singleton.isOpen_compl, rfl, hxy.symm, ?_⟩
      exact disjoint_compl_right
    rw [t2Space_iff]
    intro x y hxy
    by_cases hx : x = p
    · obtain ⟨u, v, hu, hv, hyu, hxv, huv⟩ := key y x (fun h ↦ hxy (hx.trans h.symm)) (Ne.symm hxy)
      exact ⟨v, u, hv, hu, hxv, hyu, huv.symm⟩
    · exact key x y hx hxy
  refine { toT2Space := hT2, exists_operator := ?_ }
  classical
  refine ⟨fun A B ↦ if p ∈ A then Bᶜ else A, ?_, ?_⟩
  · intro A B hA hB hAB
    by_cases hpA : p ∈ A
    · have hpB : p ∉ B := fun h ↦ (Set.disjoint_left.1 hAB hpA) h
      have hBo : IsOpen B := hopen B hpB
      simp only [hpA, ite_true]
      refine ⟨hB.isOpen_compl, Set.subset_compl_iff_disjoint_right.2 hAB, ?_⟩
      rw [hBo.isClosed_compl.closure_eq]
    · simp only [hpA, ite_false]
      refine ⟨hopen A hpA, subset_rfl, ?_⟩
      rw [hA.closure_eq]
      exact Set.subset_compl_iff_disjoint_right.2 hAB
  · intro A B A' B' hA hB hAB hA' hB' hAB' hAA' hBB'
    by_cases hpA : p ∈ A
    · have hpA' := hAA' hpA
      simp only [hpA, hpA', ite_true]
      exact compl_subset_compl.2 hBB'
    · simp only [hpA, ite_false]
      by_cases hpA' : p ∈ A'
      · simp only [hpA', ite_true]
        exact fun x hx hxB ↦ Set.disjoint_left.1 hAB' (hAA' hx) hxB
      · simp only [hpA', ite_false]; exact hAA'

end PiBase
