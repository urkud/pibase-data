module

public import Mathlib
public import PiBase.Properties.HasDispersionPoint
public import PiBase.Properties.HasGenericPoint
public import PiBase.Properties.HasPointWithUniqueNeighborhood
public import PiBase.Properties.PrepathConnectedSpace

/-!
# T000602: Path connected ∧ Has a dispersion point ∧ ¬Has a generic point ⇒ Has a point with a
  unique neighborhood
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

private lemma bc_subsingleton {X : Type*} [TopologicalSpace X] {p : X}
    (h : TotallyDisconnectedSpace ({p}ᶜ : Set X)) {T : Set X} (hT : IsPreconnected T)
    (hp : p ∉ T) : T.Subsingleton := by
  have e : Topology.IsEmbedding (Subtype.val : ({p}ᶜ : Set X) → X) := .subtypeVal
  have himg : (Subtype.val : ({p}ᶜ : Set X) → X) '' (Subtype.val ⁻¹' T) = T := by
    rw [Subtype.image_preimage_coe]
    ext y
    simp only [mem_inter_iff, mem_compl_iff, mem_singleton_iff]
    exact ⟨fun h => h.2, fun hy => ⟨fun h => hp (h ▸ hy), hy⟩⟩
  have h1 : IsPreconnected ((Subtype.val : ({p}ᶜ : Set X) → X) ⁻¹' T) := by
    rw [← e.isInducing.isPreconnected_image, himg]; exact hT
  have h2 := h1.subsingleton
  intro a ha b hb
  have hap : a ≠ p := fun h => hp (h ▸ ha)
  have hbp : b ≠ p := fun h => hp (h ▸ hb)
  exact congrArg Subtype.val (h2 (show (⟨a, hap⟩ : ({p}ᶜ : Set X)) ∈ Subtype.val ⁻¹' T from ha)
    (show (⟨b, hbp⟩ : ({p}ᶜ : Set X)) ∈ Subtype.val ⁻¹' T from hb))

private lemma bc_not_mem_closure {X : Type*} [TopologicalSpace X] {p : X}
    (h : TotallyDisconnectedSpace ({p}ᶜ : Set X)) {x y : X} (hx : x ≠ p) (hy : y ≠ p)
    (hxy : x ≠ y) : x ∉ closure {y} := by
  intro hc
  have : IsPreconnected ({x, y} : Set X) :=
    isPreconnected_singleton.subset_closure (s := {y}) (by simp) (by
      intro z hz
      rcases hz with rfl | rfl
      · exact hc
      · exact subset_closure rfl)
  refine hxy (bc_subsingleton h this ?_ (by simp) (by simp))
  simp [Ne.symm hx, Ne.symm hy]

private lemma bc_path {X : Type*} [TopologicalSpace X] {p : X}
    (h : TotallyDisconnectedSpace ({p}ᶜ : Set X)) {x : X} (hx : x ≠ p)
    (γ : unitInterval → X) (hγ : Continuous γ) (h0 : γ 0 = x) (h1 : γ 1 = p) :
    p ∈ closure {x} ∨ x ∈ closure {p} := by
  set A : Set unitInterval := γ ⁻¹' {p} with hA
  have hAne : A.Nonempty := ⟨1, h1⟩
  set s := sInf A with hs
  have hbelow : ∀ u, u < s → γ u ≠ p := by
    intro u hu hup
    exact absurd (csInf_le (OrderBot.bddBelow A) (show u ∈ A from hup)) (not_le.2 hu)
  have hconst : ∀ u, (∀ v ≤ u, γ v ≠ p) → γ u = x := by
    intro u hu
    have hpc : IsPreconnected (γ '' Icc 0 u) := isPreconnected_Icc.image _ hγ.continuousOn
    have := bc_subsingleton h hpc (by rintro ⟨v, hv, hvp⟩; exact hu v hv.2 hvp)
    exact this ⟨u, ⟨bot_le, le_rfl⟩, rfl⟩ ⟨0, ⟨le_rfl, bot_le⟩, h0⟩
  by_cases hsA : γ s = p
  · left
    have hs0 : 0 < s := by
      rcases (bot_le : (0 : unitInterval) ≤ s).lt_or_eq with h' | h'
      · exact h'
      · exfalso; apply hx; rw [← h0, ← hsA]; exact congrArg γ h'
    rw [mem_closure_iff]
    intro U hU hpU
    have hmem : γ ⁻¹' U ∈ 𝓝 s := (hU.preimage hγ).mem_nhds (by simpa [hsA])
    have hne : (Iio s : Set unitInterval).Nonempty := ⟨(0 : unitInterval), hs0⟩
    have : s ∈ closure (Iio s : Set unitInterval) := by
      rw [closure_Iio' hne]; exact Set.mem_Iic.2 le_rfl
    obtain ⟨u, hu, hu'⟩ := mem_closure_iff_nhds.1 this _ hmem
    refine ⟨x, ?_, rfl⟩
    have : γ u = x := hconst u fun v hv => hbelow v (lt_of_le_of_lt hv hu')
    rw [← this]; exact hu
  · right
    have hall : ∀ v ≤ s, γ v ≠ p := by
      intro v hv
      rcases hv.lt_or_eq with h' | h'
      · exact hbelow v h'
      · rw [h']; exact hsA
    have hxs : γ s = x := hconst s hall
    have hs1 : s < 1 := by
      rcases (le_top : s ≤ (1 : unitInterval)).lt_or_eq with h' | h'
      · exact h'
      · exfalso; apply hsA; rw [← h1]; exact congrArg γ h'
    rw [← hxs]
    refine map_mem_closure (t := {p}) (s := {u | s < u ∧ γ u = p}) hγ ?_ (fun u hu => hu.2)
    rw [mem_closure_iff_nhds]
    intro W hW
    have hW' : W ∈ 𝓝[>] s := mem_nhdsWithin_of_mem_nhds hW
    obtain ⟨b, hb, hbW⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hs1).1 hW'
    obtain ⟨c, hc1, hc2⟩ := exists_between (show s < b from hb)
    have : s < c := hc1
    obtain ⟨a, haA, hac⟩ := exists_lt_of_csInf_lt hAne (show sInf A < c from this)
    have hsa : s ≤ a := csInf_le (OrderBot.bddBelow A) haA
    have hsa' : s < a := by
      rcases hsa.lt_or_eq with h' | h'
      · exact h'
      · exfalso; exact hsA (h' ▸ haA)
    exact ⟨a, hbW ⟨hsa', hac.trans hc2⟩, hsa', haA⟩

private theorem bc_main (X : Type*) [TopologicalSpace X] (p : X)
    (hp : TotallyDisconnectedSpace ({p}ᶜ : Set X))
    (hpath : ∀ x y : X, Joined x y) (h : ¬ ∃ q : X, IsGenericPoint q (univ : Set X)) :
    ∃ q : X, 𝓝 q = ⊤ := by
  have A : ∀ x, x ≠ p → p ∈ closure {x} ∨ x ∈ closure {p} := by
    intro x hx
    obtain ⟨γ⟩ := hpath x p
    exact bc_path hp hx γ γ.continuous γ.source γ.target
  refine ⟨p, ?_⟩
  by_cases hy : ∃ y, y ≠ p ∧ y ∉ closure {p}
  · obtain ⟨y, hyp, hy⟩ := hy
    have key : ∀ x, p ∈ closure {x} := by
      intro x
      by_cases hxp : x = p
      · subst hxp; exact subset_closure rfl
      rcases A x hxp with h' | h'
      · exact h'
      · exfalso
        rcases A y hyp with h'' | h''
        · by_cases hxy : x = y
          · exact hy (hxy ▸ h')
          · exact bc_not_mem_closure hp hxp hyp hxy
              (closure_minimal (singleton_subset_iff.2 h'') isClosed_closure h')
        · exact hy h''
    refine Filter.ext fun U => ?_
    rw [mem_top]
    constructor
    · intro hU
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨z, hz, hzx⟩ := mem_closure_iff_nhds.1 (key x) U hU
      rw [mem_singleton_iff] at hzx; rwa [← hzx]
    · rintro rfl; exact univ_mem
  · exfalso
    push Not at hy
    exact h ⟨p, eq_univ_of_forall fun y => by
      by_cases hyp : y = p
      · rw [hyp]; exact subset_closure rfl
      · exact hy y hyp⟩

/-- Path connected ∧ Has a dispersion point ∧ ¬Has a generic point ⇒ Has a point with a unique
neighborhood -/
@[pibase topology T000602]
theorem hasPointWithUniqueNeighborhood_of_prepathConnectedSpace_of_hasDispersionPoint_of_not_hasGenericPoint
    (X : Type*) [TopologicalSpace X] [PrepathConnectedSpace X] [HasDispersionPoint X]
    (h : ¬HasGenericPoint X) :
    HasPointWithUniqueNeighborhood X := by
  obtain ⟨p, hp⟩ := HasDispersionPoint.exists_dispersionPoint (X := X)
  exact ⟨bc_main X p hp PrepathConnectedSpace.joined (fun hq => h ⟨hq⟩)⟩

end PiBase
