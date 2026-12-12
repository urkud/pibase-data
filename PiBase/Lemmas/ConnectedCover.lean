module

public import Mathlib

/-!
# Open covers of preconnected spaces with countable overlap
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- In a preconnected space, an open cover such that every member meets only countably many
members is countable. -/
theorem countable_of_isOpen_cover_of_preconnectedSpace {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {𝒱 : Set (Set X)} (ho : ∀ V ∈ 𝒱, IsOpen V) (hc : ⋃₀ 𝒱 = univ)
    (hf : ∀ V ∈ 𝒱, {W ∈ 𝒱 | (V ∩ W).Nonempty}.Countable) : 𝒱.Countable := by
  by_cases hne : ∃ V₀ ∈ 𝒱, V₀.Nonempty
  · obtain ⟨V₀, hV₀, hV₀ne⟩ := hne
    let T : ℕ → Set (Set X) := fun n ↦ Nat.rec {V₀} (fun _ s ↦ s ∪ ⋃ V ∈ s,
      {W ∈ 𝒱 | (V ∩ W).Nonempty}) n
    have hT0 : T 0 = {V₀} := rfl
    have hTs : ∀ n, T (n + 1) = T n ∪ ⋃ V ∈ T n, {W ∈ 𝒱 | (V ∩ W).Nonempty} := fun n ↦ rfl
    have hTsub : ∀ n, T n ⊆ 𝒱 := by
      intro n
      induction n with
      | zero => simpa [hT0] using hV₀
      | succ n ih =>
        rw [hTs]
        exact union_subset ih (iUnion₂_subset fun V _ ↦ fun W hW ↦ hW.1)
    have hTc : ∀ n, (T n).Countable := by
      intro n
      induction n with
      | zero => simp [hT0]
      | succ n ih =>
        rw [hTs]
        exact ih.union (ih.biUnion fun V hV ↦ hf V (hTsub n hV))
    let 𝒲 : Set (Set X) := ⋃ n, T n
    have h𝒲c : 𝒲.Countable := countable_iUnion hTc
    have h𝒲sub : 𝒲 ⊆ 𝒱 := iUnion_subset hTsub
    have hclosed : ∀ V ∈ 𝒲, ∀ W ∈ 𝒱, (V ∩ W).Nonempty → W ∈ 𝒲 := by
      intro V hV W hW hVW
      obtain ⟨n, hn⟩ := mem_iUnion.1 hV
      refine mem_iUnion.2 ⟨n + 1, ?_⟩
      rw [hTs]
      exact Or.inr (mem_biUnion hn ⟨hW, hVW⟩)
    have hAo : IsOpen (⋃₀ 𝒲) := isOpen_sUnion fun V hV ↦ ho V (h𝒲sub hV)
    have hAc : IsClosed (⋃₀ 𝒲) := by
      rw [← isOpen_compl_iff]
      have : (⋃₀ 𝒲)ᶜ = ⋃₀ (𝒱 \ 𝒲) := by
        ext x
        simp only [mem_compl_iff, mem_sUnion, Set.mem_sdiff]
        constructor
        · intro hx
          obtain ⟨V, hV, hxV⟩ : x ∈ ⋃₀ 𝒱 := by rw [hc]; trivial
          exact ⟨V, ⟨hV, fun hV𝒲 ↦ hx ⟨V, hV𝒲, hxV⟩⟩, hxV⟩
        · rintro ⟨V, ⟨hV, hV𝒲⟩, hxV⟩ ⟨W, hW, hxW⟩
          exact hV𝒲 (hclosed W hW V hV ⟨x, hxW, hxV⟩)
      rw [this]
      exact isOpen_sUnion fun V hV ↦ ho V hV.1
    have hAne : (⋃₀ 𝒲).Nonempty := by
      obtain ⟨x, hx⟩ := hV₀ne
      exact ⟨x, V₀, mem_iUnion.2 ⟨0, by simp [hT0]⟩, hx⟩
    have hAu : ⋃₀ 𝒲 = univ := IsClopen.eq_univ ⟨hAc, hAo⟩ hAne
    refine (h𝒲c.union (countable_singleton ∅)).mono fun V hV ↦ ?_
    by_cases hVe : V = ∅
    · exact Or.inr hVe
    · obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.1 hVe
      have : x ∈ ⋃₀ 𝒲 := by rw [hAu]; trivial
      obtain ⟨W, hW, hxW⟩ := this
      exact Or.inl (hclosed W hW V hV ⟨x, hxW, hx⟩)
  · push Not at hne
    exact (countable_singleton (∅ : Set X)).mono fun V hV ↦ hne V hV

end PiBase
