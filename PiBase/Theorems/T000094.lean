module

public import Mathlib
public import PiBase.Properties.BiconnectedSpace
public import PiBase.Properties.InjectivelyPathConnectedSpace

/-!
# T000094: Injectively path connected ∧ Has multiple points ⇒ ¬Biconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

section Aux

variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]

/-- Auxiliary for `isPreconnected_union_compl_inter`. Let `Cᶜ ⊆ u ∪ v` be split by
open sets `u ⊇ Y` and `v`, and let `u'`, `v'` be open sets splitting `C ∪ (Cᶜ ∩ v)`.
If `C ⊆ u'`, then `C ∪ (Cᶜ ∩ v) ⊆ u'`. -/
private lemma union_inter_subset_of_subset {Y C u v u' v' : Set X} (hY : Y.Nonempty)
    (hYC : Y ⊆ Cᶜ) (hv : IsOpen v) (hu : IsOpen u) (hcov : Cᶜ ⊆ u ∪ v)
    (hdisj : Cᶜ ∩ (u ∩ v) = ∅) (hYu : Y ⊆ u)
    (hu' : IsOpen u') (hv' : IsOpen v') (hcov' : C ∪ (Cᶜ ∩ v) ⊆ u' ∪ v')
    (hdisj' : (C ∪ (Cᶜ ∩ v)) ∩ (u' ∩ v') = ∅) (hCu' : C ⊆ u') :
    C ∪ (Cᶜ ∩ v) ⊆ u' := by
  have hL : (v ∩ v')ᶜ = u ∪ u' := by
    ext p
    simp only [mem_compl_iff, mem_inter_iff, not_and, mem_union]
    constructor
    · intro h
      by_cases hpC : p ∈ C
      · exact .inr (hCu' hpC)
      · rcases hcov hpC with hpu | hpv
        · exact .inl hpu
        · rcases hcov' (.inr ⟨hpC, hpv⟩) with h' | h'
          exacts [.inr h', absurd h' (h hpv)]
    · rintro (hpu | hpu') hpv hpv'
      · by_cases hpC : p ∈ C
        · exact eq_empty_iff_forall_notMem.1 hdisj' p ⟨.inl hpC, hCu' hpC, hpv'⟩
        · exact eq_empty_iff_forall_notMem.1 hdisj p ⟨hpC, hpu, hpv⟩
      · by_cases hpC : p ∈ C
        · exact eq_empty_iff_forall_notMem.1 hdisj' p ⟨.inl hpC, hpu', hpv'⟩
        · exact eq_empty_iff_forall_notMem.1 hdisj' p ⟨.inr ⟨hpC, hpv⟩, hpu', hpv'⟩
  have hclopen : IsClopen (v ∩ v') :=
    ⟨isOpen_compl_iff.1 (hL ▸ hu.union hu'), hv.inter hv'⟩
  have hempty : v ∩ v' = ∅ := by
    refine (isClopen_iff.1 hclopen).resolve_right fun h ↦ ?_
    obtain ⟨y, hy⟩ := hY
    have hyv : y ∈ v ∩ v' := h ▸ mem_univ y
    exact eq_empty_iff_forall_notMem.1 hdisj y ⟨hYC hy, hYu hy, hyv.1⟩
  rintro p (hpC | ⟨hpC, hpv⟩)
  · exact hCu' hpC
  · rcases hcov' (.inr ⟨hpC, hpv⟩) with h | h
    · exact h
    · exact absurd (hempty ▸ ⟨hpv, h⟩ : p ∈ (∅ : Set X)) (notMem_empty p)

/-- Let `C` be a preconnected set in a preconnected space, and let `u`, `v` be open sets splitting
`Cᶜ` with `Cᶜ ∩ u` nonempty. Then `C ∪ (Cᶜ ∩ v)` is preconnected. -/
private theorem isPreconnected_union_compl_inter {C u v : Set X} (hC : IsPreconnected C)
    (hu : IsOpen u) (hv : IsOpen v) (hcov : Cᶜ ⊆ u ∪ v) (hdisj : Cᶜ ∩ (u ∩ v) = ∅)
    (hne : (Cᶜ ∩ u).Nonempty) :
    IsPreconnected (C ∪ (Cᶜ ∩ v)) := by
  have hYC : Cᶜ ∩ u ⊆ Cᶜ := inter_subset_left
  have hYu : Cᶜ ∩ u ⊆ u := inter_subset_right
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u' v' hu' hv' hcov' hdisj'
  have hC' := isPreconnected_iff_subset_of_disjoint.1 hC u' v' hu' hv'
    (subset_union_left.trans hcov')
    (subset_empty_iff.1 (hdisj' ▸ inter_subset_inter_left _ subset_union_left))
  rcases hC' with hCu' | hCv'
  · exact .inl (union_inter_subset_of_subset hne hYC hv hu hcov hdisj hYu hu' hv' hcov'
      hdisj' hCu')
  · refine .inr (union_inter_subset_of_subset hne hYC hv hu hcov hdisj hYu hv' hu' ?_ ?_ hCv')
    · rwa [union_comm v']
    · rwa [inter_comm v']

/-- Auxiliary for `isPreconnected_compl_connectedComponentIn`: the part of `Cᶜ` on the side of
`Y` is everything. -/
private lemma compl_connectedComponentIn_subset {Y u v : Set X} {z : X} (hY : Y.Nonempty)
    (hz : z ∉ Y) (hu : IsOpen u) (hv : IsOpen v)
    (hcov : (connectedComponentIn Yᶜ z)ᶜ ⊆ u ∪ v)
    (hdisj : (connectedComponentIn Yᶜ z)ᶜ ∩ (u ∩ v) = ∅) (hYu : Y ⊆ u) :
    (connectedComponentIn Yᶜ z)ᶜ ⊆ u := by
  set C := connectedComponentIn Yᶜ z
  have hYC : Y ⊆ Cᶜ := fun y hy hyC ↦ connectedComponentIn_subset _ _ hyC hy
  have hpre : IsPreconnected (C ∪ (Cᶜ ∩ v)) := isPreconnected_union_compl_inter
    isPreconnected_connectedComponentIn hu hv hcov hdisj (hY.mono (subset_inter hYC hYu))
  have hsub : C ∪ (Cᶜ ∩ v) ⊆ C := by
    refine hpre.subset_connectedComponentIn (.inl (mem_connectedComponentIn hz)) ?_
    rintro p (hpC | ⟨hpC, hpv⟩)
    · exact connectedComponentIn_subset _ _ hpC
    · exact fun hpY ↦ eq_empty_iff_forall_notMem.1 hdisj p ⟨hpC, hYu hpY, hpv⟩
  intro p hpC
  rcases hcov hpC with h | h
  · exact h
  · exact absurd (hsub (.inr ⟨hpC, h⟩)) hpC

/-- In a preconnected space, the complement of a connected component of the complement of a
nonempty preconnected set is preconnected. -/
private lemma isPreconnected_compl_connectedComponentIn {Y : Set X} (hY : Y.Nonempty)
    (hYc : IsPreconnected Y) (z : X) : IsPreconnected (connectedComponentIn Yᶜ z)ᶜ := by
  by_cases hz : z ∈ Y
  · rw [connectedComponentIn_eq_empty (notMem_compl_iff.2 hz), compl_empty]
    exact isPreconnected_univ
  have hYC : Y ⊆ (connectedComponentIn Yᶜ z)ᶜ :=
    fun y hy hyC ↦ connectedComponentIn_subset _ _ hyC hy
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hcov hdisj
  rcases isPreconnected_iff_subset_of_disjoint.1 hYc u v hu hv (hYC.trans hcov)
    (subset_empty_iff.1 (hdisj ▸ inter_subset_inter_left _ hYC)) with hYu | hYv
  · exact .inl (compl_connectedComponentIn_subset hY hz hu hv hcov hdisj hYu)
  · refine .inr (compl_connectedComponentIn_subset hY hz hv hu ?_ ?_ hYv)
    · rwa [union_comm]
    · rwa [inter_comm v]

end Aux

/-- Injectively path connected ∧ Has multiple points ⇒ ¬Biconnected -/
@[pibase topology T000094]
theorem not_biconnectedSpace_of_injectivelyPathConnectedSpace_of_nontrivial (X : Type*)
    [TopologicalSpace X] [InjectivelyPathConnectedSpace X] [Nontrivial X] :
    ¬BiconnectedSpace X := by
  intro hX
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨γ, hγ⟩ := InjectivelyPathConnectedSpace.exists_path x y hxy
  have hinj : InjOn γ.extend (Icc 0 1) := fun s hs t ht hst ↦ by
    rw [γ.extend_apply hs, γ.extend_apply ht] at hst
    exact congrArg Subtype.val (hγ hst)
  set Y := γ.extend '' Icc 0 (1 / 3)
  set C := connectedComponentIn Yᶜ y
  have hY : IsPreconnected Y := isPreconnected_Icc.image _ γ.continuous_extend.continuousOn
  have hZ : γ.extend '' Ioc (1 / 3) 1 ⊆ C := by
    refine (isPreconnected_Ioc.image _ γ.continuous_extend.continuousOn).subset_connectedComponentIn
      ⟨1, ⟨by norm_num, le_rfl⟩, γ.extend_one⟩ ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hts⟩
    have := hinj ⟨ht.1, ht.2.trans (by norm_num)⟩ ⟨hs.1.le.trans' (by norm_num), hs.2⟩ hts
    linarith [ht.2, hs.1]
  refine hX.not_partition Cᶜ C disjoint_compl_left (compl_union_self C)
    (isPreconnected_compl_connectedComponentIn (Y := Y) ⟨x, 0, by norm_num, γ.extend_zero⟩ hY y)
    isPreconnected_connectedComponentIn ?_ ?_
  · have hYC : Y ⊆ Cᶜ := fun p hp hpC ↦ connectedComponentIn_subset _ _ hpC hp
    refine ⟨γ.extend 0, hYC ⟨0, by norm_num, rfl⟩, γ.extend (1 / 3),
      hYC ⟨1 / 3, by norm_num, rfl⟩, fun h ↦ ?_⟩
    have := hinj (by norm_num) (by norm_num) h
    norm_num at this
  · refine ⟨γ.extend (1 / 2), hZ ⟨1 / 2, by norm_num, rfl⟩, γ.extend 1,
      hZ ⟨1, by norm_num, rfl⟩, fun h ↦ ?_⟩
    have := hinj (by norm_num) (by norm_num) h
    norm_num at this

end PiBase
