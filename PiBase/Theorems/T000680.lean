module

public import Mathlib
public import PiBase.Properties.StronglyChoquetSpace

/-!
# T000680: Weakly locally compact ∧ $R_1$ ⇒ Strongly Choquet
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Weakly locally compact ∧ $R_1$ ⇒ Strongly Choquet -/
@[pibase topology T000680]
theorem stronglyChoquetSpace_of_weaklyLocallyCompactSpace_of_r1Space (X : Type*)
    [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [R1Space X] :
    StronglyChoquetSpace X := by
  have key : ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U ∧ IsCompact (closure V) := by
    intro x U hU hxU
    obtain ⟨K, hK, hKx⟩ := WeaklyLocallyCompactSpace.exists_compact_mem_nhds x
    have hW : interior K ∩ U ∈ 𝓝 x :=
      inter_mem (interior_mem_nhds.2 hKx) (hU.mem_nhds hxU)
    obtain ⟨t, ht, htc, hts⟩ := exists_mem_nhds_isClosed_subset hW
    refine ⟨interior t, isOpen_interior, mem_interior_iff_mem_nhds.2 ht, ?_, ?_⟩
    · exact (closure_minimal interior_subset htc).trans (hts.trans inter_subset_right)
    · refine hK.of_isClosed_subset isClosed_closure ?_
      exact (closure_minimal interior_subset htc).trans
        (hts.trans (inter_subset_left.trans interior_subset))
  classical
  let S : X → Set X → Set X := fun x U ↦
    if h : IsOpen U ∧ x ∈ U then Classical.choose (key x U h.1 h.2) else U
  have hS : ∀ x U, IsOpen U → x ∈ U → IsOpen (S x U) ∧ x ∈ S x U ∧ closure (S x U) ⊆ U ∧
      IsCompact (closure (S x U)) := by
    intro x U hU hx
    have := Classical.choose_spec (key x U hU hx)
    simpa [S, hU, hx] using this
  refine ⟨⟨fun n h ↦ S (h (Fin.last n)).1 (h (Fin.last n)).2, ?_, ?_⟩⟩
  · intro n h hU hx
    exact ⟨(hS _ _ hU hx).1, (hS _ _ hU hx).2.1, (hS _ _ hU hx).2.2.1.trans' subset_closure⟩
  · intro m hm hsub
    have hsub' : ∀ n, (m (n + 1)).2 ⊆ S (m n).1 (m n).2 := fun n ↦ by
      simpa using hsub n
    let F : ℕ → Set X := fun n ↦ closure (S (m n).1 (m n).2)
    have hF := fun n ↦ hS (m n).1 (m n).2 (hm n).1 (hm n).2
    have hanti : ∀ n, F (n + 1) ⊆ F n := fun n ↦
      ((hF (n + 1)).2.2.1.trans (hsub' n)).trans subset_closure
    have hne : ∀ n, (F n).Nonempty := fun n ↦ ⟨(m n).1, subset_closure (hF n).2.1⟩
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F hanti
      hne (hF 0).2.2.2 fun n ↦ isClosed_closure
    exact ⟨z, mem_iInter.2 fun n ↦ (hF n).2.2.1 (mem_iInter.1 hz n)⟩

end PiBase
