module

public import Mathlib
public import PiBase.Properties.BiconnectedSpace
public import PiBase.Properties.CardinalityGeFour
public import PiBase.Properties.UltraconnectedSpace

/-!
# T000555: Hyperconnected ∧ Ultraconnected ∧ Cardinality $\geq 4$ ⇒ ¬Biconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase

/-- Hyperconnected ∧ Ultraconnected ∧ Cardinality $\geq 4$ ⇒ ¬Biconnected -/
@[pibase topology T000555]
theorem not_biconnectedSpace_of_preirreducibleSpace_of_ultraconnectedSpace_of_cardinalityGeFour
    (X : Type*) [TopologicalSpace X] [PreirreducibleSpace X] [UltraconnectedSpace X]
    [CardinalityGeFour X] :
    ¬BiconnectedSpace X := by
  intro hB
  have h4 : 4 ≤ #X := CardinalityGeFour.le
  have h2 : ∀ s : Set X, #s ≤ 2 → sᶜ.Nontrivial := by
    intro s hs
    by_contra hn
    rw [Set.not_nontrivial_iff] at hn
    have h1 : #(sᶜ : Set X) ≤ 1 := Cardinal.mk_le_one_iff_set_subsingleton.2 hn
    have := Cardinal.mk_sum_compl s
    have h3 : #X ≤ 3 := by
      rw [← this]
      calc #s + #(sᶜ : Set X) ≤ 2 + 1 := add_le_add hs h1
        _ = 3 := by norm_num
    have := h4.trans h3
    norm_num at this
  have hpair : ∀ a b : X, #({a, b} : Set X) ≤ 2 := fun a b => by
    calc #({a, b} : Set X) ≤ #({b} : Set X) + 1 := Cardinal.mk_insert_le
      _ = 2 := by simp; norm_num
  have hhyper : ∀ u v : Set X, IsOpen u → IsOpen v → u.Nonempty → v.Nonempty →
      (u ∩ v).Nonempty := fun u v hu hv ⟨s, hs⟩ ⟨t, ht⟩ => by
    obtain ⟨z, -, hz⟩ := PreirreducibleSpace.isPreirreducible_univ (X := X) u v hu hv
      ⟨s, trivial, hs⟩ ⟨t, trivial, ht⟩
    exact ⟨z, hz⟩
  have hultra : ∀ A B : Set X, IsClosed A → IsClosed B → A.Nonempty → B.Nonempty →
      (A ∩ B).Nonempty := UltraconnectedSpace.inter_nonempty
  have L : ∀ S : Set X, ((∀ W, IsOpen W → W.Nonempty → ¬ W ⊆ Sᶜ) ∨
      (∀ F, IsClosed F → F.Nonempty → ¬ F ⊆ Sᶜ)) → IsPreconnected S := by
    intro S h u v hu hv hS ⟨s, hsS, hsu⟩ ⟨t, htS, htv⟩
    by_contra hne
    have hdis : ∀ z ∈ S, z ∈ u → z ∉ v := fun z hz hzu hzv => hne ⟨z, hz, hzu, hzv⟩
    rcases h with h | h
    · refine h (u ∩ v) (hu.inter hv) (hhyper u v hu hv ⟨s, hsu⟩ ⟨t, htv⟩) ?_
      rintro z ⟨hzu, hzv⟩ hzS
      exact hdis z hzS hzu hzv
    · refine h (uᶜ ∩ vᶜ) (hu.isClosed_compl.inter hv.isClosed_compl) ?_ ?_
      · exact hultra _ _ hu.isClosed_compl hv.isClosed_compl
          ⟨t, fun htu => hdis t htS htu htv⟩ ⟨s, fun hsv => hdis s hsS hsu hsv⟩
      · rintro z ⟨hzu, hzv⟩ hzS
        rcases hS hzS with h' | h'
        exacts [hzu h', hzv h']
  suffices ∃ A : Set X, A.Nontrivial ∧ Aᶜ.Nontrivial ∧ IsPreconnected A ∧ IsPreconnected Aᶜ by
    obtain ⟨A, hA, hAc, hpA, hpAc⟩ := this
    exact hB.not_partition A Aᶜ disjoint_compl_right (union_compl_self A) hpA hpAc hA hAc
  by_cases H : ∀ U : Set X, IsOpen U → U.Nontrivial → Uᶜ.Subsingleton
  · by_cases hα : ∃ x0, IsOpen ({x0} : Set X)
    · obtain ⟨x0, hx0⟩ := hα
      have hz : ∃ z, z ≠ x0 ∧ ¬ IsClosed ({z} : Set X) := by
        by_contra hz
        push Not at hz
        have hc : ({x0}ᶜ : Set X).Nontrivial := by
          have := h2 {x0} (by simp)
          exact this
        obtain ⟨z1, h1, z2, h2', hne⟩ := hc
        obtain ⟨w, hw1, hw2⟩ := hultra _ _ (hz z1 (by simpa using h1)) (hz z2 (by simpa using h2'))
          ⟨z1, rfl⟩ ⟨z2, rfl⟩
        exact hne ((mem_singleton_iff.1 hw1).symm.trans (mem_singleton_iff.1 hw2))
      obtain ⟨z, hzx, hzc⟩ := hz
      have hA2 : ({x0, z} : Set X)ᶜ.Nontrivial := h2 _ (hpair x0 z)
      refine ⟨{x0, z}, ⟨x0, mem_insert _ _, z, mem_insert_of_mem _ rfl, hzx.symm⟩, hA2, ?_, ?_⟩
      · refine L _ (Or.inl fun W hW hne hsub => ?_)
        obtain ⟨w, hw, hwx⟩ := hhyper W {x0} hW hx0 hne ⟨x0, rfl⟩
        rw [mem_singleton_iff] at hwx
        subst hwx
        exact hsub hw (Or.inl rfl)
      · refine L _ (Or.inr fun F hF hne hsub => ?_)
        rw [compl_compl] at hsub
        have hn : Fᶜ.Nontrivial := hA2.mono (compl_subset_compl.2 hsub)
        have hsing : F.Subsingleton := by
          have := H Fᶜ hF.isOpen_compl hn
          rwa [compl_compl] at this
        obtain ⟨y, hy⟩ := hne
        have hFy : F = {y} := hsing.eq_singleton_of_mem hy
        rcases hsub hy with rfl | hyz
        · rw [hFy] at hF
          rcases isClopen_iff.1 (⟨hF, hx0⟩ : IsClopen ({y} : Set X)) with h | h
          · exact (singleton_nonempty y).ne_empty h
          · have : z ∈ ({y} : Set X) := h ▸ mem_univ z
            exact hzx (mem_singleton_iff.1 this)
        · rw [mem_singleton_iff] at hyz
          subst hyz
          rw [hFy] at hF
          exact hzc hF
    · push Not at hα
      have hM : ∀ S : Set X, Sᶜ.Nontrivial → ∀ W, IsOpen W → W.Nonempty → ¬ W ⊆ S := by
        intro S hS W hW ⟨w, hw⟩ hsub
        have hn : Wᶜ.Nontrivial := hS.mono (compl_subset_compl.2 hsub)
        have hsing : W.Subsingleton := by
          by_contra hns
          have := H W hW (Set.not_subsingleton_iff.1 hns)
          exact (Set.not_subsingleton_iff.2 hn) this
        have : W = {w} := hsing.eq_singleton_of_mem hw
        exact hα w (this ▸ hW)
      obtain ⟨a, -, b, -, hab⟩ := (h2 ∅ (by simp) : (∅ : Set X)ᶜ.Nontrivial)
      have hA2 : ({a, b} : Set X)ᶜ.Nontrivial := h2 _ (hpair a b)
      have hA : ({a, b} : Set X).Nontrivial := ⟨a, mem_insert _ _, b, mem_insert_of_mem _ rfl, hab⟩
      refine ⟨{a, b}, hA, hA2, L _ (Or.inl fun W hW hne => ?_), L _ (Or.inl fun W hW hne => ?_)⟩
      · exact hM _ (by rwa [compl_compl]) W hW hne
      · rw [compl_compl]; exact hM _ hA2 W hW hne
  · push Not at H
    obtain ⟨U, hU, hUn, hUc⟩ := H
    have hUcn : Uᶜ.Nontrivial := hUc
    refine ⟨U, hUn, hUcn, L _ (Or.inl fun W hW hne hsub => ?_),
      L _ (Or.inr fun F hF hne hsub => ?_)⟩
    · obtain ⟨w, hw, hwU⟩ := hhyper W U hW hU hne hUn.nonempty
      exact hsub hw hwU
    · obtain ⟨w, hw, hwU⟩ := hultra F Uᶜ hF hU.isClosed_compl hne hUcn.nonempty
      exact hsub hw hwU

end PiBase
