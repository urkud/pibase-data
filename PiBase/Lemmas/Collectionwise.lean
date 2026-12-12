module

public import Mathlib
public import PiBase.Properties.CollectionwiseNormalSpace

/-!
# Lemmas about collectionwise normal spaces
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

universe u

variable {X : Type u} [TopologicalSpace X]

/-- Collectionwise normality is invariant under homeomorphisms. -/
theorem CollectionwiseNormalSpace.of_homeomorph {Y : Type u} [TopologicalSpace Y] (e : X ≃ₜ Y)
    [CollectionwiseNormalSpace X] : CollectionwiseNormalSpace Y := by
  refine ⟨fun ι F hFc hFd ↦ ?_⟩
  have hd : IsDiscreteFamily fun i ↦ e ⁻¹' F i := by
    intro x
    obtain ⟨U, hU, hsub⟩ := hFd (e x)
    refine ⟨e ⁻¹' U, e.continuous.continuousAt.preimage_mem_nhds hU, fun i hi j hj ↦ hsub ?_ ?_⟩
    · obtain ⟨y, hy, hyU⟩ := hi
      exact ⟨e y, hy, hyU⟩
    · obtain ⟨y, hy, hyU⟩ := hj
      exact ⟨e y, hy, hyU⟩
  obtain ⟨V, hV, hdisj⟩ := CollectionwiseNormalSpace.exists_disjoint ι (fun i ↦ e ⁻¹' F i)
    (fun i ↦ (hFc i).preimage e.continuous) hd
  refine ⟨fun i ↦ e.symm ⁻¹' V i, fun i ↦ ⟨(hV i).1.preimage e.symm.continuous, ?_⟩,
    fun i j hij ↦ ?_⟩
  · intro y hy
    exact (hV i).2 (show e.symm y ∈ e ⁻¹' F i by simpa using hy)
  · exact (hdisj hij).preimage e.symm

/-- If `F` is a discrete family of nonempty sets, choosing a point in each gives an injective map
whose range is a discrete subspace, closed if `X` is `T₁` and the sets are closed. -/
theorem exists_injective_discrete_of_isDiscreteFamily {ι : Type*} (F : ι → Set X)
    (hF : IsDiscreteFamily F) :
    ∃ g : {i // (F i).Nonempty} → X, Function.Injective g ∧ (∀ i, g i ∈ F i.1) ∧
      DiscreteTopology (range g) ∧ LocallyFinite fun i ↦ ({g i} : Set X) := by
  choose g hg using fun i : {i // (F i).Nonempty} ↦ i.2
  have hinj : Function.Injective g := by
    intro i j hij
    obtain ⟨U, hU, hsub⟩ := hF (g i)
    refine Subtype.ext (hsub ⟨g i, hg i, mem_of_mem_nhds hU⟩ ⟨g i, ?_, mem_of_mem_nhds hU⟩)
    rw [hij]; exact hg j
  refine ⟨g, hinj, hg, ?_, ?_⟩
  · rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨_, i, rfl⟩
    obtain ⟨U, hU, hsub⟩ := hF (g i)
    refine isOpen_induced_iff.2 ⟨interior U, isOpen_interior, ?_⟩
    ext ⟨_, j, rfl⟩
    simp only [mem_preimage, mem_singleton_iff, ]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have : j.1 = i.1 := hsub ⟨g j, hg j, interior_subset h⟩ ⟨g i, hg i, mem_of_mem_nhds hU⟩
      rw [Subtype.ext this]
    · have h' : g j = g i := congrArg Subtype.val h
      rw [h']; exact mem_interior_iff_mem_nhds.2 hU
  · intro x
    obtain ⟨U, hU, hsub⟩ := hF x
    refine ⟨U, hU, ?_⟩
    have : Function.Injective (Subtype.val : {i // (F i).Nonempty} → ι) := Subtype.val_injective
    refine (hsub.finite.preimage this.injOn).subset ?_
    intro i hi
    obtain ⟨y, hy, hyU⟩ := hi
    obtain rfl : y = g i := hy
    exact ⟨g i, hg i, hyU⟩

/-- In a normal space, a family of closed sets is collectionwise normal as soon as every discrete
family of closed sets has only countably many nonempty members. -/
theorem collectionwiseNormalSpace_of_normalSpace_of_countable [NormalSpace X]
    (h : ∀ (ι : Type u) (F : ι → Set X), (∀ i, IsClosed (F i)) → IsDiscreteFamily F →
      {i | (F i).Nonempty}.Countable) : CollectionwiseNormalSpace X := by
  refine ⟨fun ι F hFc hFd ↦ ?_⟩
  have hlf : LocallyFinite F := by
    intro x
    obtain ⟨U, hU, hsub⟩ := hFd x
    exact ⟨U, hU, hsub.finite⟩
  have hcount := h ι F hFc hFd
  set ι' : Set ι := {i | (F i).Nonempty} with hι'
  have : Countable ι' := hcount.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι'
  have hdis : ∀ i j, i ≠ j → Disjoint (F i) (F j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    obtain ⟨U, hU, hsub⟩ := hFd x
    exact hij (hsub ⟨x, hxi, mem_of_mem_nhds hU⟩ ⟨x, hxj, mem_of_mem_nhds hU⟩)
  have hV : ∀ i, ∃ V, IsOpen V ∧ F i ⊆ V ∧ ∀ j, j ≠ i → Disjoint (closure V) (F j) := by
    intro i
    have hcl : IsClosed (⋃ j : {j // j ≠ i}, F j) :=
      (hlf.comp_injective Subtype.val_injective).isClosed_iUnion fun j ↦ hFc j.1
    have hsub : F i ⊆ (⋃ j : {j // j ≠ i}, F j)ᶜ := by
      intro x hx hx'
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
      exact (hdis i j (Ne.symm j.2)).le_bot ⟨hx, hj⟩
    obtain ⟨V, hVo, hFV, hVc⟩ := normal_exists_closure_subset (hFc i) hcl.isOpen_compl hsub
    refine ⟨V, hVo, hFV, fun j hj ↦ ?_⟩
    rw [Set.disjoint_left]
    intro x hx hxj
    exact hVc hx (mem_iUnion.2 ⟨⟨j, hj⟩, hxj⟩)
  choose V hVo hFV hVd using hV
  classical
  let U : ι → Set X := fun i ↦
    if h : i ∈ ι' then V i \ ⋃ j ∈ {j : ι' | e j < e ⟨i, h⟩}, closure (V j) else ∅
  have hfin : ∀ n : ℕ, {j : ι' | e j < n}.Finite := fun n ↦
    ((Set.finite_Iio n).preimage he.injOn)
  have hUsub : ∀ i, U i ⊆ V i := by
    intro i
    by_cases h : i ∈ ι'
    · simp only [U, dif_pos h]; exact diff_subset
    · simp [U, dif_neg h]
  refine ⟨U, fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
  · by_cases h : i ∈ ι'
    · simp only [U, dif_pos h]
      exact (hVo i).sdiff ((hfin _).isClosed_biUnion fun _ _ ↦ isClosed_closure)
    · simp [U, dif_neg h]
  · by_cases h : i ∈ ι'
    · simp only [U, dif_pos h]
      intro x hx
      refine ⟨hFV i hx, ?_⟩
      simp only [mem_iUnion, exists_prop, not_exists, not_and]
      intro j hj hxj
      have hji : (j : ι) ≠ i := by
        rintro hji
        have : j = ⟨i, h⟩ := Subtype.ext hji
        subst this; exact lt_irrefl _ (show e ⟨i, h⟩ < e ⟨i, h⟩ from hj)
      exact (hVd j i (Ne.symm hji)).le_bot ⟨hxj, hx⟩
    · have : F i = ∅ := by
        by_contra hne
        exact h (ne_empty_iff_nonempty.1 hne)
      simp [this]
  · have key : ∀ i j, i ≠ j → (∀ hi : i ∈ ι', ∀ hj : j ∈ ι', e ⟨i, hi⟩ < e ⟨j, hj⟩ →
        Disjoint (U i) (U j)) := by
      intro i j hij hi hj hlt
      simp only [U, dif_pos hj]
      rw [Set.disjoint_left]
      intro x hxi hxj
      refine hxj.2 (mem_iUnion₂.2 ⟨⟨i, hi⟩, hlt, subset_closure (hUsub i hxi)⟩)
    by_cases hi : i ∈ ι'
    · by_cases hj : j ∈ ι'
      · rcases lt_trichotomy (e ⟨i, hi⟩) (e ⟨j, hj⟩) with hlt | heq | hgt
        · exact key i j hij hi hj hlt
        · exact absurd (congrArg Subtype.val (he heq)) hij
        · exact (key j i (Ne.symm hij) hj hi hgt).symm
      · simp [U, dif_neg hj]
    · simp [U, dif_neg hi]

end PiBase
