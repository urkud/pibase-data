module

public import Mathlib
public import PiBase.Properties.FullyNormalSpace

/-!
# T000453: Normal ∧ Paracompact ⇒ Fully normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- In a normal paracompact space, every open cover has an open barycentric refinement. -/
theorem exists_barycentric_refinement_of_normalSpace_of_paracompactSpace {X : Type*}
    [TopologicalSpace X] [NormalSpace X] [ParacompactSpace X] (𝒰 : Set (Set X))
    (h𝒰 : IsOpenSetCover 𝒰) :
    ∃ 𝒲, IsOpenSetCover 𝒲 ∧ ∀ z, ∃ U ∈ 𝒰, pointStar z 𝒲 ⊆ U := by
  classical
  obtain ⟨t, hto, htc, htl, ht𝒰⟩ := precise_refinement (fun U : 𝒰 ↦ (U : Set X))
    (fun U ↦ h𝒰.1 U U.2) (by rw [← sUnion_eq_iUnion]; exact h𝒰.2)
  obtain ⟨w, hwc, hwo, hwt⟩ := exists_iUnion_eq_closure_subset hto htl.point_finite htc
  set W : X → Set X := fun x ↦ (⋂ i ∈ {i | x ∈ closure (w i)}, t i) ∩
    (⋃ i ∈ {i | x ∉ closure (w i)}, closure (w i))ᶜ
  have hWo : ∀ x, IsOpen (W x) := by
    intro x
    refine IsOpen.inter ?_ ?_
    · refine ((htl.point_finite x).subset fun i hi ↦ hwt i hi).isOpen_biInter fun i _ ↦ hto i
    · rw [isOpen_compl_iff]
      have : (⋃ i ∈ {i | x ∉ closure (w i)}, closure (w i)) =
          ⋃ i, (if x ∈ closure (w i) then ∅ else closure (w i)) := by
        ext y; simp only [mem_iUnion, mem_ofPred_eq]
        constructor
        · rintro ⟨i, hi, hy⟩; exact ⟨i, by simp [hi, hy]⟩
        · rintro ⟨i, hy⟩; split_ifs at hy with hi
          · exact hy.elim
          · exact ⟨i, hi, hy⟩
      rw [this]
      refine LocallyFinite.isClosed_iUnion ?_ fun i ↦ ?_
      · refine htl.subset fun i ↦ ?_
        split_ifs
        · exact empty_subset _
        · exact hwt i
      · split_ifs
        · exact isClosed_empty
        · exact isClosed_closure
  have hxW : ∀ x, x ∈ W x := by
    intro x
    refine ⟨mem_iInter₂.2 fun i hi ↦ hwt i hi, ?_⟩
    simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists]
    exact fun i hi h ↦ hi h
  refine ⟨range W, ⟨by rintro _ ⟨x, rfl⟩; exact hWo x,
    eq_univ_of_forall fun x ↦ ⟨W x, ⟨x, rfl⟩, hxW x⟩⟩, fun z ↦ ?_⟩
  obtain ⟨i, hzi⟩ := mem_iUnion.1 (hwc.symm ▸ mem_univ z : z ∈ ⋃ i, w i)
  refine ⟨i, i.2, ?_⟩
  rintro y ⟨_, ⟨⟨x, rfl⟩, hzx⟩, hyx⟩
  have hxi : x ∈ closure (w i) := by
    by_contra hxi
    exact hzx.2 (mem_iUnion₂.2 ⟨i, hxi, subset_closure hzi⟩)
  exact ht𝒰 i (mem_iInter₂.1 hyx.1 i hxi)

/-- Normal ∧ Paracompact ⇒ Fully normal -/
@[pibase topology T000453]
theorem fullyNormalSpace_of_normalSpace_of_paracompactSpace (X : Type*) [TopologicalSpace X]
    [NormalSpace X] [ParacompactSpace X] :
    FullyNormalSpace X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  obtain ⟨𝒲₁, h𝒲₁, h₁⟩ := exists_barycentric_refinement_of_normalSpace_of_paracompactSpace 𝒰 h𝒰
  obtain ⟨𝒲₂, h𝒲₂, h₂⟩ := exists_barycentric_refinement_of_normalSpace_of_paracompactSpace 𝒲₁ h𝒲₁
  refine ⟨{V ∈ 𝒲₂ | V.Nonempty}, ⟨fun V hV ↦ h𝒲₂.1 V hV.1, ?_⟩, ?_⟩
  · refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨V, hV, hxV⟩ := mem_sUnion.1 (h𝒲₂.2.symm ▸ mem_univ x : x ∈ ⋃₀ 𝒲₂)
    exact ⟨V, ⟨hV, x, hxV⟩, hxV⟩
  · rintro V ⟨hV, z, hzV⟩
    obtain ⟨U, hU, hzU⟩ := h₁ z
    refine ⟨U, hU, ?_⟩
    rintro a ⟨V', ⟨⟨hV', -⟩, y, hyV', hyV⟩, haV'⟩
    obtain ⟨W, hW, hyW⟩ := h₂ y
    refine hzU ⟨W, ⟨hW, hyW ⟨V, ⟨hV, hyV⟩, hzV⟩⟩, hyW ⟨V', ⟨hV', hyV'⟩, haV'⟩⟩

end PiBase
