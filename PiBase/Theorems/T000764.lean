module

public import Mathlib
public import PiBase.Lemmas.OpenPartition
public import PiBase.Properties.UltranormalSpace
public import PiBase.Properties.UltraparacompactSpace

/-!
# T000764: Ultraparacompact ⇒ Ultranormal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Ultraparacompact ⇒ Ultranormal -/
@[pibase topology T000764]
theorem ultranormalSpace_of_ultraparacompactSpace (X : Type*) [TopologicalSpace X]
    [UltraparacompactSpace X] :
    UltranormalSpace X := by
  refine ⟨fun A B hA hB hAB => ?_⟩
  obtain ⟨𝒱, h𝒱, href, hd⟩ := UltraparacompactSpace.exists_refinement {Aᶜ, Bᶜ}
    ⟨by rintro U (rfl | rfl); exacts [hA.isOpen_compl, hB.isOpen_compl], by
      rw [eq_univ_iff_forall]; intro x
      by_cases hx : x ∈ A
      · exact ⟨Bᶜ, by simp, fun hb => disjoint_left.1 hAB hx hb⟩
      · exact ⟨Aᶜ, by simp, hx⟩⟩
  have key : ∀ V ∈ 𝒱, ¬ ((V ∩ A).Nonempty ∧ (V ∩ B).Nonempty) := by
    rintro V hV ⟨⟨a, haV, haA⟩, ⟨b, hbV, hbB⟩⟩
    obtain ⟨U, hU, hVU⟩ := href V hV
    rcases hU with rfl | rfl
    · exact hVU haV haA
    · exact hVU hbV hbB
  refine ⟨⋃₀ {V ∈ 𝒱 | (V ∩ A).Nonempty}, ⋃₀ {V ∈ 𝒱 | (V ∩ B).Nonempty},
    isClopen_sUnion_of_pairwiseDisjoint h𝒱 hd _ fun V hV => hV.1,
    isClopen_sUnion_of_pairwiseDisjoint h𝒱 hd _ fun V hV => hV.1, ?_, ?_, ?_⟩
  · intro a ha
    have : a ∈ ⋃₀ 𝒱 := by rw [h𝒱.2]; trivial
    obtain ⟨V, hV, haV⟩ := this
    exact ⟨V, ⟨hV, a, haV, ha⟩, haV⟩
  · intro b hb
    have : b ∈ ⋃₀ 𝒱 := by rw [h𝒱.2]; trivial
    obtain ⟨V, hV, hbV⟩ := this
    exact ⟨V, ⟨hV, b, hbV, hb⟩, hbV⟩
  · rw [disjoint_left]
    rintro x ⟨V, ⟨hV, hVA⟩, hxV⟩ ⟨W, ⟨hW, hWB⟩, hxW⟩
    by_cases hVW : V = W
    · subst hVW
      exact key V hV ⟨hVA, hWB⟩
    · exact disjoint_left.1 (hd hV hW hVW) hxV hxW


end PiBase
