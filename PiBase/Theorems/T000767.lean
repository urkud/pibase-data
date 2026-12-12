module

public import Mathlib
public import PiBase.Properties.UltranormalSpace
public import PiBase.Properties.UltraparacompactSpace

/-!
# T000767: Paracompact ∧ Ultranormal ⇒ Ultraparacompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Paracompact ∧ Ultranormal ⇒ Ultraparacompact -/
@[pibase topology T000767]
theorem ultraparacompactSpace_of_paracompactSpace_of_ultranormalSpace (X : Type*)
    [TopologicalSpace X] [ParacompactSpace X] [UltranormalSpace X] :
    UltraparacompactSpace X := by
  have hnormal : NormalSpace X := ⟨fun s t hs ht hd => by
    obtain ⟨U, V, hU, hV, hsU, htV, hUV⟩ := UltranormalSpace.exists_clopen s t hs ht hd
    exact ⟨U, V, hU.isOpen, hV.isOpen, hsU, htV, hUV⟩⟩
  refine ⟨fun 𝒰 h𝒰 => ?_⟩
  have hcov : ⋃ i : 𝒰, (i : Set X) = univ := by
    rw [iUnion_coe_set, ← sUnion_eq_biUnion]; exact h𝒰.2
  obtain ⟨v, hvo, hvc, hvl, hvu⟩ := precise_refinement (fun i : 𝒰 => (i : Set X))
    (fun i => h𝒰.1 _ i.2) hcov
  obtain ⟨w, hwc, hwo, hwcl⟩ := exists_iUnion_eq_closure_subset hvo
    (fun x => LocallyFinite.point_finite hvl x) hvc
  have hQ : ∀ i : 𝒰, ∃ Q : Set X, IsClopen Q ∧ closure (w i) ⊆ Q ∧ Q ⊆ v i := by
    intro i
    obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := UltranormalSpace.exists_clopen (closure (w i))
      (v i)ᶜ isClosed_closure (hvo i).isClosed_compl (by
        rw [disjoint_compl_right_iff_subset]; exact hwcl i)
    refine ⟨U, hU, hAU, fun x hx => ?_⟩
    by_contra hxv
    exact disjoint_left.1 hUV hx (hBV hxv)
  choose Q hQc hQw hQv using hQ
  have hQl : LocallyFinite Q := hvl.subset hQv
  have hQcov : ⋃ i, Q i = univ := by
    rw [eq_univ_iff_forall]
    intro x
    have : x ∈ ⋃ i, w i := by rw [hwc]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.1 this
    exact mem_iUnion.2 ⟨i, hQw i (subset_closure hi)⟩
  let r : 𝒰 → 𝒰 → Prop := WellOrderingRel
  have hwo : IsWellOrder 𝒰 r := WellOrderingRel.isWellOrder
  let R : 𝒰 → Set X := fun i => Q i \ ⋃ j ∈ {j | r j i}, Q j
  have hRclopen : ∀ i, IsClopen (R i) := by
    intro i
    refine (hQc i).diff ⟨?_, ?_⟩
    · have : ⋃ j ∈ {j | r j i}, Q j = ⋃ j : {j | r j i}, Q j := by simp
      rw [this]
      exact (hQl.comp_injective Subtype.val_injective).isClosed_iUnion fun j => (hQc j).isClosed
    · exact isOpen_biUnion fun j _ => (hQc j).isOpen
  refine ⟨range R, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; exact (hRclopen i).isOpen
  · rw [eq_univ_iff_forall]
    intro x
    obtain ⟨i, hi, hmin⟩ := hwo.wf.has_min {i | x ∈ Q i} (by
      have : x ∈ ⋃ i, Q i := by rw [hQcov]; trivial
      obtain ⟨i, hi⟩ := mem_iUnion.1 this
      exact ⟨i, hi⟩)
    refine ⟨R i, ⟨i, rfl⟩, hi, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro j hj hxj
    exact hmin j hxj hj
  · rintro _ ⟨i, rfl⟩
    exact ⟨i, i.2, (sdiff_subset.trans (hQv i)).trans (hvu i)⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    have hij : i ≠ j := fun h => hne (h ▸ rfl)
    rw [Function.onFun, disjoint_left]
    intro x hxi hxj
    rcases trichotomous_of r i j with h | h | h
    · exact hxj.2 (mem_iUnion₂.2 ⟨i, h, hxi.1⟩)
    · exact hij h
    · exact hxi.2 (mem_iUnion₂.2 ⟨j, h, hxj.1⟩)

end PiBase
