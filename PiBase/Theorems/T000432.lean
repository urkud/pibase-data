module

public import Mathlib
public import PiBase.Properties.BiconnectedSpace
public import PiBase.Properties.CardinalityGeFour
public import PiBase.Properties.HasDispersionPoint

/-!
# T000432: Biconnected ∧ Alexandrov ∧ Cardinality $\geq 4$ ⇒ Has a dispersion point
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Biconnected ∧ Alexandrov ∧ Cardinality $\geq 4$ ⇒ Has a dispersion point -/
@[pibase topology T000432]
theorem hasDispersionPoint_of_biconnectedSpace_of_alexandrovDiscrete_of_cardinalityGeFour
    (X : Type*) [TopologicalSpace X] [BiconnectedSpace X] [AlexandrovDiscrete X]
    [CardinalityGeFour X] :
    HasDispersionPoint X := by
  -- `R x y`: the points `x` and `y` are comparable in the specialization order
  have : Nontrivial X := Cardinal.one_lt_iff_nontrivial.1
    (lt_of_lt_of_le (by norm_num) (CardinalityGeFour.le (X := X)))
  let R : X → X → Prop := fun x y ↦ x ⤳ y ∨ y ⤳ x
  have hRsymm : ∀ {x y}, R x y → R y x := fun h ↦ h.symm
  have hpair : ∀ {x y}, R x y → IsPreconnected ({x, y} : Set X) := by
    have : ∀ {x y : X}, x ⤳ y → IsPreconnected ({x, y} : Set X) := fun {x y} h ↦
      isPreconnected_singleton.subset_closure (singleton_subset_iff.2 (mem_insert _ _))
        (insert_subset_iff.2 ⟨subset_closure rfl,
          singleton_subset_iff.2 (specializes_iff_mem_closure.1 h)⟩)
    rintro x y (h | h)
    · exact this h
    · rw [pair_comm]; exact this h
  -- a set closed under comparability is clopen
  have hL : ∀ C : Set X, (∀ x ∈ C, ∀ y, R x y → y ∈ C) → IsClopen C := by
    intro C hC
    refine ⟨?_, isOpen_iff_forall_specializes.2 fun x y hxy hy ↦ ?_⟩
    · refine isOpen_compl_iff.1 (isOpen_iff_forall_specializes.2 fun x y hxy hy hx ↦ ?_)
      exact hy (hC x hx y (Or.inl hxy))
    · exact hC y hy x (Or.inr hxy)
  -- every point is comparable with some other point
  have hdeg : ∀ x, ∃ y, y ≠ x ∧ R x y := by
    intro x
    by_contra! hx
    have hcl : IsClopen ({x} : Set X) := hL {x} fun z hz y hzy ↦ by
      rw [mem_singleton_iff] at hz ⊢
      subst hz
      by_contra hne
      exact hx y hne hzy
    obtain ⟨y, hy⟩ := exists_ne x
    rcases isClopen_iff.1 hcl with h | h
    · exact (singleton_nonempty x).ne_empty h
    · exact hy (h ▸ mem_univ y : y ∈ ({x} : Set X))
  -- there are no two disjoint comparable pairs
  have hC : ∀ a b c d, a ≠ b → c ≠ d → R a b → R c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      False := by
    intro a b c d hab hcd hRab hRcd hac had hbc hbd
    set Y : Set X := {c, d}ᶜ
    have haY : a ∈ Y := by simp [Y, hac, had]
    set A := connectedComponentIn Y a
    have hAY : A ⊆ Y := connectedComponentIn_subset _ _
    have hcomp : ∀ x y, x ∈ Y → y ∈ Y → R x y → y ∈ connectedComponentIn Y x :=
      fun x y hx hy hxy ↦ (hpair hxy).subset_connectedComponentIn (mem_insert _ _)
        (insert_subset_iff.2 ⟨hx, singleton_subset_iff.2 hy⟩) (mem_insert_of_mem _ rfl)
    have hbA : b ∈ A := hcomp a b haY (by simp [Y, hbc, hbd]) hRab
    have hcdB : ({c, d} : Set X) ⊆ Aᶜ := fun x hx hxA ↦ hAY hxA hx
    refine BiconnectedSpace.not_partition A Aᶜ disjoint_compl_right (union_compl_self A)
      isPreconnected_connectedComponentIn ?_ ⟨a, mem_connectedComponentIn haY, b, hbA, hab⟩
      ⟨c, hcdB (mem_insert _ _), d, hcdB (mem_insert_of_mem _ rfl), hcd⟩
    refine isPreconnected_of_forall c fun y hy ↦ ?_
    by_cases hyY : y ∈ Y
    swap
    · exact ⟨{c, d}, hcdB, mem_insert _ _, not_not.1 hyY, hpair hRcd⟩
    set D := connectedComponentIn Y y
    have hDB : D ⊆ Aᶜ := fun z hzD hzA ↦ by
      have h1 := connectedComponentIn_eq hzD
      have h2 := connectedComponentIn_eq hzA
      exact hy (by rw [show A = D from h2.trans h1.symm]; exact mem_connectedComponentIn hyY)
    have hex : ∃ z ∈ D, ∃ w ∈ ({c, d} : Set X), R z w := by
      by_contra! hno
      have hcl := hL D fun z hz w hzw ↦ by
        have hwY : w ∈ Y := fun hw ↦ hno z hz w hw hzw
        show w ∈ connectedComponentIn Y y
        rw [connectedComponentIn_eq hz]
        exact hcomp z w (connectedComponentIn_subset _ _ hz) hwY hzw
      rcases isClopen_iff.1 hcl with h | h
      · exact h.subset (mem_connectedComponentIn hyY)
      · exact connectedComponentIn_subset Y y (h.symm.subset (mem_univ c)) (mem_insert _ _)
    obtain ⟨z, hzD, w, hw, hzw⟩ := hex
    refine ⟨D ∪ {z, w} ∪ {c, d}, union_subset (union_subset hDB ?_) hcdB,
      Or.inr (mem_insert _ _), Or.inl (Or.inl (mem_connectedComponentIn hyY)), ?_⟩
    · exact insert_subset_iff.2 ⟨hDB hzD, singleton_subset_iff.2 (hcdB hw)⟩
    · refine IsPreconnected.union w (Or.inr (mem_insert_of_mem _ rfl)) hw ?_ (hpair hRcd)
      exact IsPreconnected.union z hzD (mem_insert _ _) isPreconnected_connectedComponentIn
        (hpair hzw)
  have hC' : ∀ a b c d, a ≠ b → c ≠ d → R a b → R c d → a = c ∨ a = d ∨ b = c ∨ b = d := by
    intro a b c d hab hcd hRab hRcd
    by_contra! h
    exact hC a b c d hab hcd hRab hRcd h.1 h.2.1 h.2.2.1 h.2.2.2
  -- some point lies in all comparable pairs
  obtain ⟨p, hp⟩ : ∃ p, ∀ x y, x ≠ p → y ≠ p → x ≠ y → R x y → False := by
    obtain ⟨a⟩ := (inferInstance : Nonempty X)
    obtain ⟨b, hba, hRab⟩ := hdeg a
    by_contra! H
    obtain ⟨c, d, hca, hda, hcd, hRcd, -⟩ := H a
    obtain ⟨c', d', hcb, hdb, hcd', hRcd', -⟩ := H b
    obtain ⟨d1, hd1a, hd1b, hR1⟩ : ∃ d1, d1 ≠ a ∧ d1 ≠ b ∧ R b d1 := by
      rcases hC' a b c d hba.symm hcd hRab hRcd with h | h | rfl | rfl
      · exact absurd h.symm hca
      · exact absurd h.symm hda
      · exact ⟨d, hda, hcd.symm, hRcd⟩
      · exact ⟨c, hca, hcd, hRsymm hRcd⟩
    obtain ⟨d2, hd2a, hd2b, hR2⟩ : ∃ d2, d2 ≠ a ∧ d2 ≠ b ∧ R a d2 := by
      rcases hC' a b c' d' hba.symm hcd' hRab hRcd' with rfl | rfl | h | h
      · exact ⟨d', hcd'.symm, hdb, hRcd'⟩
      · exact ⟨c', hcd', hcb, hRsymm hRcd'⟩
      · exact absurd h.symm hcb
      · exact absurd h.symm hdb
    obtain rfl : d1 = d2 := by
      rcases hC' b d1 a d2 hd1b.symm hd2a.symm hR1 hR2 with h | h | h | h
      · exact absurd h hba
      · exact absurd h.symm hd2b
      · exact absurd h hd1a
      · exact h
    obtain ⟨q, hqa, hqb, hqd⟩ : ∃ q, q ≠ a ∧ q ≠ b ∧ q ≠ d1 := by
      by_contra! hq
      have hsurj : Function.Surjective ![a, b, d1] := by
        intro q
        by_cases h1 : q = a
        · exact ⟨0, by simp [h1]⟩
        by_cases h2 : q = b
        · exact ⟨1, by simp [h2]⟩
        exact ⟨2, by simp [hq q h1 h2]⟩
      have h4 := (CardinalityGeFour.le (X := X)).trans
        (by simpa using Cardinal.lift_mk_le_lift_mk_of_surjective hsurj)
      norm_num at h4
    obtain ⟨z, hzq, hRqz⟩ := hdeg q
    have e1 := hC' q z a b hzq.symm hba.symm hRqz hRab
    have e2 := hC' q z b d1 hzq.symm hd1b.symm hRqz hR1
    have e3 := hC' q z a d1 hzq.symm hd1a.symm hRqz hR2
    simp only [hqa, hqb, hqd, false_or] at e1 e2 e3
    rcases e1 with rfl | rfl
    · rcases e2 with h | h
      · exact hba h.symm
      · exact hd1a h.symm
    · rcases e3 with h | h
      · exact hba h
      · exact hd1b h.symm
  have : DiscreteTopology ({p}ᶜ : Set X) := by
    refine discreteTopology_iff_isOpen_singleton.2 fun x ↦
      isOpen_iff_forall_specializes.2 fun y z hyz hz ↦ ?_
    rw [mem_singleton_iff] at hz ⊢
    subst hz
    by_contra hne
    exact hp y z y.2 z.2 (fun h ↦ hne (Subtype.ext h)) (Or.inl (hyz.map continuous_subtypeVal))
  exact { toPreconnectedSpace := inferInstance, exists_dispersionPoint := ⟨p, inferInstance⟩ }

end PiBase
