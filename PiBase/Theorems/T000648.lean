module

public import Mathlib
public import PiBase.Properties.CollectionwiseNormalSpace
public import PiBase.Properties.StronglyCollectionwiseNormalSpace

/-!
# T000648: Strongly collectionwise normal ⇒ Collectionwise normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Strongly collectionwise normal ⇒ Collectionwise normal -/
@[pibase topology T000648]
theorem collectionwiseNormalSpace_of_stronglyCollectionwiseNormalSpace (X : Type*)
    [TopologicalSpace X] [StronglyCollectionwiseNormalSpace X] :
    CollectionwiseNormalSpace X := by
  refine ⟨fun ι F hF hdisc ↦ ?_⟩
  have hlf : LocallyFinite F := fun x ↦ by
    obtain ⟨W, hW, hs⟩ := hdisc x
    exact ⟨W, hW, hs.finite⟩
  have hsub : ∀ {x i j}, x ∈ F i → x ∈ F j → i = j := fun {x i j} hi hj ↦ by
    obtain ⟨W, hW, hs⟩ := hdisc x
    exact hs ⟨x, hi, mem_of_mem_nhds hW⟩ ⟨x, hj, mem_of_mem_nhds hW⟩
  set H : ι → Set X := fun i ↦ ⋃ j : {j // j ≠ i}, F j with hH
  have hHc : ∀ i, IsClosed (H i) := fun i ↦
    (hlf.comp_injective Subtype.val_injective).isClosed_iUnion fun j ↦ hF j
  have hEc : IsClosed (⋃ i, F i) := hlf.isClosed_iUnion hF
  set U : Set (X × X) := (⋃ i, (H i)ᶜ ×ˢ (H i)ᶜ) ∪ (⋃ i, F i)ᶜ ×ˢ (⋃ i, F i)ᶜ with hU
  have hUn : U ∈ 𝓝ˢ (diagonal X) := by
    rw [mem_nhdsSet_iff_forall]
    rintro ⟨a, b⟩ (hab : a = b)
    subst hab
    by_cases ha : a ∈ ⋃ i, F i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 ha
      have haH : a ∈ (H i)ᶜ := by
        simp only [hH, mem_compl_iff, mem_iUnion, not_exists]
        exact fun j hj ↦ j.2 (hsub hj hi)
      refine mem_of_superset ((((hHc i).isOpen_compl.prod (hHc i).isOpen_compl)).mem_nhds
        ⟨haH, haH⟩) ?_
      exact fun p hp ↦ Or.inl (mem_iUnion.2 ⟨i, hp⟩)
    · exact mem_of_superset ((hEc.isOpen_compl.prod hEc.isOpen_compl).mem_nhds ⟨ha, ha⟩)
        fun p hp ↦ Or.inr hp
  obtain ⟨V, hV, hVU⟩ := StronglyCollectionwiseNormalSpace.exists_comp U hUn
  obtain ⟨V', hV'o, hdV', hV'V⟩ := mem_nhdsSet_iff_exists.1 hV
  set V'' : Set (X × X) := V' ∩ Prod.swap ⁻¹' V' with hV''
  have hV''o : IsOpen V'' := hV'o.inter (hV'o.preimage continuous_swap)
  refine ⟨fun i ↦ ⋃ y ∈ F i, Prod.mk y ⁻¹' V'', fun i ↦ ⟨?_, fun y hy ↦ ?_⟩, ?_⟩
  · exact isOpen_biUnion fun y _ ↦ hV''o.preimage (Continuous.prodMk_right y)
  · exact mem_biUnion hy ⟨hdV' (mem_diagonal y), hdV' (mem_diagonal y)⟩
  · intro i j hij
    refine disjoint_left.2 fun x hxi hxj ↦ hij ?_
    simp only [mem_iUnion, mem_preimage] at hxi hxj
    obtain ⟨yi, hyi, hi⟩ := hxi
    obtain ⟨yj, hyj, hj⟩ := hxj
    have := hVU (a := (yi, yj)) ⟨x, hV'V hi.1, hV'V hj.2⟩
    rcases this with h | h
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      have e1 : i = k := by
        by_contra hne
        exact hk.1 (mem_iUnion.2 ⟨⟨i, hne⟩, hyi⟩)
      have e2 : j = k := by
        by_contra hne
        exact hk.2 (mem_iUnion.2 ⟨⟨j, hne⟩, hyj⟩)
      exact e1.trans e2.symm
    · exact absurd (mem_iUnion.2 ⟨i, hyi⟩) h.1

end PiBase
