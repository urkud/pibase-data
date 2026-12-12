module

public import Mathlib
public import PiBase.Properties.KLindelofSpace
public import PiBase.Properties.OmegaLindelofSpace
public import PiBase.Lemmas.OmegaCover

/-!
# T000364: $k$-Lindelöf ⇒ $\omega$-Lindelöf
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $k$-Lindelöf ⇒ $\omega$-Lindelöf -/
@[pibase topology T000364]
theorem omegaLindelofSpace_of_kLindelofSpace (X : Type*) [TopologicalSpace X] [KLindelofSpace X] :
    OmegaLindelofSpace X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  have hm : ∀ m, ∃ 𝒞 ⊆ 𝒰, 𝒞.Countable ∧ ∀ f : Fin m → X, ∃ U ∈ 𝒞, range f ⊆ U := by
    intro m
    by_cases hu : univ ∈ tupleCover 𝒰 m
    · obtain ⟨-, 𝒮, h𝒮, hfin, hS⟩ := hu
      exact ⟨𝒮, h𝒮, hfin.countable, fun f ↦ hS f (subset_univ _)⟩
    obtain ⟨𝒲, h𝒲, hc, hk⟩ := KLindelofSpace.exists_countable _ (isKCover_tupleCover h𝒰 m hu)
    have hp : ∀ W, ∃ 𝒮 : Set (Set X), W ∈ tupleCover 𝒰 m → 𝒮 ⊆ 𝒰 ∧ 𝒮.Finite ∧
        ∀ f : Fin m → X, range f ⊆ W → ∃ U ∈ 𝒮, range f ⊆ U := by
      intro W
      by_cases hW : W ∈ tupleCover 𝒰 m
      · obtain ⟨-, 𝒮, h⟩ := hW
        exact ⟨𝒮, fun _ ↦ h⟩
      · exact ⟨∅, fun h ↦ (hW h).elim⟩
    choose 𝒮 h𝒮 using hp
    refine ⟨⋃ W ∈ 𝒲, 𝒮 W, iUnion₂_subset fun W hW ↦ (h𝒮 W (h𝒲 hW)).1,
      hc.biUnion fun W hW ↦ (h𝒮 W (h𝒲 hW)).2.1.countable, fun f ↦ ?_⟩
    obtain ⟨W, hW, hfW⟩ := hk.2.2 _ (finite_range f).isCompact
    obtain ⟨U, hU, hfU⟩ := (h𝒮 W (h𝒲 hW)).2.2 f hfW
    exact ⟨U, mem_iUnion₂.2 ⟨W, hW, hU⟩, hfU⟩
  choose 𝒞 h𝒞 hc hf using hm
  refine ⟨⋃ m, 𝒞 m, iUnion_subset h𝒞, countable_iUnion hc, fun U hU ↦ h𝒰.1 U
    (iUnion_subset h𝒞 hU), fun hu ↦ h𝒰.2.1 (iUnion_subset h𝒞 hu), fun F hF ↦ ?_⟩
  obtain ⟨m, f, rfl⟩ := hF.fin_embedding
  obtain ⟨U, hU, hfU⟩ := hf m f
  exact ⟨U, mem_iUnion.2 ⟨m, hU⟩, hfU⟩

end PiBase
