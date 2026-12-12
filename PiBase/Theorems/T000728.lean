module

public import Mathlib
public import PiBase.Properties.SubmetacompactSpace
public import PiBase.Properties.SubparacompactSpace

/-!
# T000728: Subparacompact ⇒ Submetacompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Subparacompact ⇒ Submetacompact -/
@[pibase topology T000728]
theorem submetacompactSpace_of_subparacompactSpace (X : Type*) [TopologicalSpace X]
    [SubparacompactSpace X] :
    SubmetacompactSpace X := by
  refine ⟨fun 𝒰 h𝒰 => ?_⟩
  obtain ⟨𝒱, h1, h2, h3, 𝒱ₙ, rfl, h4⟩ := SubparacompactSpace.exists_refinement 𝒰 h𝒰
  have hc : ∀ n, ∀ V ∈ 𝒱ₙ n, IsClosed V := fun n V hV => h2 V (mem_iUnion.2 ⟨n, hV⟩)
  have huniq : ∀ n, ∀ V ∈ 𝒱ₙ n, ∀ V' ∈ 𝒱ₙ n, ∀ x, x ∈ V → x ∈ V' → V = V' := by
    intro n V hV V' hV' x hx hx'
    obtain ⟨U, hU, hsub⟩ := h4 n x
    have := @hsub ⟨V, hV⟩ ⟨x, hx, mem_of_mem_nhds hU⟩ ⟨V', hV'⟩ ⟨x, hx', mem_of_mem_nhds hU⟩
    exact congrArg Subtype.val this
  have hclosed : ∀ n (ℬ : Set (Set X)), ℬ ⊆ 𝒱ₙ n → IsClosed (⋃₀ ℬ) := by
    intro n ℬ hℬ
    have hlf : LocallyFinite (fun B : ℬ => (B : Set X)) := by
      intro x
      obtain ⟨U, hU, hsub⟩ := h4 n x
      exact ⟨U, hU, (hsub.finite).preimage (Set.inclusion_injective hℬ).injOn⟩
    have := hlf.isClosed_iUnion fun B => hc n B (hℬ B.2)
    rwa [← sUnion_eq_iUnion] at this
  have hg : ∀ V : Set X, ∃ U : Set X, V ∈ ⋃ n, 𝒱ₙ n → U ∈ 𝒰 ∧ V ⊆ U := by
    intro V
    by_cases h : V ∈ ⋃ n, 𝒱ₙ n
    · obtain ⟨U, hU, hVU⟩ := h3 V h
      exact ⟨U, fun _ => ⟨hU, hVU⟩⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose g hg using hg
  refine ⟨fun n => {W | (∃ V ∈ 𝒱ₙ n, W = g V ∩ (⋃₀ (𝒱ₙ n \ {V}))ᶜ) ∨
    ∃ U ∈ 𝒰, W = U ∩ (⋃₀ 𝒱ₙ n)ᶜ}, fun n => ⟨⟨?_, ?_⟩, ?_⟩, fun x => ?_⟩
  · rintro W (⟨V, hV, rfl⟩ | ⟨U, hU, rfl⟩)
    · exact ((h𝒰.1 _ (hg V (mem_iUnion.2 ⟨n, hV⟩)).1).inter
        (hclosed n _ diff_subset).isOpen_compl)
    · exact (h𝒰.1 _ hU).inter (hclosed n _ subset_rfl).isOpen_compl
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ ⋃₀ 𝒱ₙ n
    · obtain ⟨V, hV, hxV⟩ := hx
      refine ⟨_, Or.inl ⟨V, hV, rfl⟩, (hg V (mem_iUnion.2 ⟨n, hV⟩)).2 hxV, ?_⟩
      rintro ⟨V', ⟨hV', hne⟩, hxV'⟩
      exact hne (huniq n V hV V' hV' x hxV hxV').symm
    · have : x ∈ ⋃₀ 𝒰 := by rw [h𝒰.2]; trivial
      obtain ⟨U, hU, hxU⟩ := this
      exact ⟨_, Or.inr ⟨U, hU, rfl⟩, hxU, hx⟩
  · rintro W (⟨V, hV, rfl⟩ | ⟨U, hU, rfl⟩)
    · exact ⟨g V, (hg V (mem_iUnion.2 ⟨n, hV⟩)).1, inter_subset_left⟩
    · exact ⟨U, hU, inter_subset_left⟩
  · have : x ∈ ⋃₀ ⋃ n, 𝒱ₙ n := by rw [h1]; trivial
    obtain ⟨V₀, hV₀, hxV₀⟩ := this
    obtain ⟨n, hn⟩ := mem_iUnion.1 hV₀
    refine ⟨n, (Set.finite_singleton (g V₀ ∩ (⋃₀ (𝒱ₙ n \ {V₀}))ᶜ)).subset ?_⟩
    rintro W ⟨(⟨V, hV, rfl⟩ | ⟨U, hU, rfl⟩), hxW⟩
    · have : V = V₀ := by
        by_contra hne
        exact hxW.2 ⟨V₀, ⟨hn, hne ∘ Eq.symm⟩, hxV₀⟩
      subst this; rfl
    · exact absurd ⟨V₀, hn, hxV₀⟩ hxW.2

end PiBase
