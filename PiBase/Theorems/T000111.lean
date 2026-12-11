module

public import Mathlib
public import PiBase.Properties.BiconnectedSpace
public import PiBase.Properties.CardinalityGeFour

/-!
# T000111: Biconnected ∧ Cardinality $\geq 4$ ⇒ $T_0$

If `x ≠ y` are inseparable, then `C = {x, y}` is connected. If `Cᶜ` is connected, then `C`, `Cᶜ`
is a forbidden partition. Otherwise `Cᶜ` splits into two separated nonempty parts `P`, `Q`;
then `C ∪ P` and `C ∪ Q` are connected, hence so are `{x} ∪ P` and `{y} ∪ Q` (collapse `y`
onto `x`, resp. `x` onto `y`), and these form a forbidden partition.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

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

end Aux

/-- The map collapsing `b` onto an inseparable point `a` is continuous. -/
private lemma continuous_collapse {X : Type*} [TopologicalSpace X] [DecidableEq X] {a b : X}
    (h : Inseparable a b) : Continuous fun z ↦ if z = b then a else z := by
  refine continuous_def.2 fun W hW ↦ ?_
  convert hW using 1
  ext z
  by_cases hz : z = b
  · subst hz
    simpa using h.mem_open_iff hW
  · simp [hz]

/-- Biconnected ∧ Cardinality $\geq 4$ ⇒ $T_0$ -/
@[pibase topology T000111]
theorem t0Space_of_biconnectedSpace_of_cardinalityGeFour (X : Type*) [TopologicalSpace X]
    [BiconnectedSpace X] [CardinalityGeFour X] :
    T0Space X := by
  classical
  by_contra hT0
  rw [t0Space_iff_inseparable] at hT0
  push Not at hT0
  obtain ⟨x, y, hxy, hne⟩ := hT0
  set C : Set X := {x, y} with hC_def
  have hC : IsPreconnected C := isPreconnected_singleton.subset_closure
    (singleton_subset_iff.2 (mem_insert x _))
    (insert_subset (subset_closure rfl) (singleton_subset_iff.2
      (specializes_iff_mem_closure.1 hxy.specializes)))
  have hxC : x ∈ C := mem_insert x _
  have hyC : y ∈ C := mem_insert_of_mem x rfl
  by_cases hR : IsPreconnected Cᶜ
  · refine BiconnectedSpace.not_partition C Cᶜ disjoint_compl_right (union_compl_self C) hC hR
      ⟨x, hxC, y, hyC, hne⟩ ?_
    by_contra hs
    rw [not_nontrivial_iff] at hs
    have hle : #X ≤ 3 := by
      rcases hs.eq_empty_or_singleton with h | ⟨z, h⟩
      · calc #X = #(univ : Set X) := mk_univ.symm
          _ ≤ #C := mk_le_mk_of_subset fun p _ ↦ by
            by_contra hp
            exact (h ▸ hp : p ∈ (∅ : Set X))
          _ ≤ #({y} : Set X) + 1 := mk_insert_le
          _ = 2 := by rw [mk_singleton]; norm_num
          _ ≤ 3 := by norm_num
      · calc #X = #(univ : Set X) := mk_univ.symm
          _ ≤ #(insert z C : Set X) := mk_le_mk_of_subset fun p _ ↦ by
            by_cases hp : p ∈ C
            · exact mem_insert_of_mem _ hp
            · exact .inl (h ▸ hp : p ∈ ({z} : Set X))
          _ ≤ #C + 1 := mk_insert_le
          _ ≤ #({y} : Set X) + 1 + 1 := by gcongr; exact mk_insert_le
          _ = 3 := by rw [mk_singleton]; norm_num
    have := (CardinalityGeFour.le (X := X)).trans hle
    norm_num at this
  · rw [isPreconnected_iff_subset_of_disjoint] at hR
    push Not at hR
    obtain ⟨u, v, hu, hv, hcov, hdisj, hnu, hnv⟩ := hR
    obtain ⟨p, hpC, hpv⟩ := not_subset.1 hnv
    obtain ⟨q, hqC, hqu⟩ := not_subset.1 hnu
    have hpu : p ∈ u := (hcov hpC).resolve_right hpv
    have hqv : q ∈ v := (hcov hqC).resolve_left hqu
    have hP := isPreconnected_union_compl_inter hC hu hv hcov hdisj ⟨p, hpC, hpu⟩
    have hQ := isPreconnected_union_compl_inter hC hv hu (by rwa [union_comm])
      (by rwa [inter_comm v]) ⟨q, hqC, hqv⟩
    have himg : ∀ a b, a ≠ b → ({a, b} : Set X) = C → ∀ S ⊆ Cᶜ,
        (fun z ↦ if z = b then a else z) '' (C ∪ S) = insert a S := by
      intro a b hab hCab S hS
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        by_cases hwb : w = b
        · simp [hwb]
        · simp only [hwb, ↓reduceIte]
          rcases hw with hw | hw
          · rw [← hCab] at hw
            rcases hw with rfl | rfl
            exacts [mem_insert _ _, absurd rfl hwb]
          · exact mem_insert_of_mem _ hw
      · rintro (rfl | hz)
        · exact ⟨z, .inl (hCab ▸ mem_insert z _), by simp [hab]⟩
        · have hzb : z ≠ b := fun h ↦ hS hz (hCab ▸ h ▸ mem_insert_of_mem _ rfl)
          exact ⟨z, .inr hz, by simp [hzb]⟩
    have hA := himg x y hne rfl (Cᶜ ∩ u) inter_subset_left ▸
      hQ.image _ (continuous_collapse hxy).continuousOn
    have hB := himg y x hne.symm (pair_comm _ _) (Cᶜ ∩ v) inter_subset_left ▸
      hP.image _ (continuous_collapse hxy.symm).continuousOn
    refine BiconnectedSpace.not_partition _ _ ?_ ?_ hA hB
      ⟨x, mem_insert _ _, p, mem_insert_of_mem _ ⟨hpC, hpu⟩, fun h ↦ hpC (h ▸ hxC)⟩
      ⟨y, mem_insert _ _, q, mem_insert_of_mem _ ⟨hqC, hqv⟩, fun h ↦ hqC (h ▸ hyC)⟩
    · refine disjoint_left.2 ?_
      rintro z (rfl | ⟨hzC, hzu⟩) (h | ⟨hzC', hzv⟩)
      · exact hne h
      · exact hzC' hxC
      · exact hzC (h ▸ hyC)
      · exact eq_empty_iff_forall_notMem.1 hdisj z ⟨hzC, hzu, hzv⟩
    · refine eq_univ_of_forall fun z ↦ ?_
      by_cases hz : z ∈ C
      · rcases hz with rfl | rfl
        exacts [.inl (mem_insert _ _), .inr (mem_insert _ _)]
      · rcases hcov hz with h | h
        exacts [.inl (mem_insert_of_mem _ ⟨hz, h⟩), .inr (mem_insert_of_mem _ ⟨hz, h⟩)]

end PiBase
