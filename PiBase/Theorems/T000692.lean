module

public import Mathlib
public import PiBase.Properties.StronglyParacompactSpace

/-!
# T000692: Connected ∧ Strongly paracompact ⇒ Lindelöf
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Connected ∧ Strongly paracompact ⇒ Lindelöf -/
@[pibase topology T000692]
theorem lindelofSpace_of_preconnectedSpace_of_stronglyParacompactSpace (X : Type*)
    [TopologicalSpace X] [PreconnectedSpace X] [StronglyParacompactSpace X] :
    LindelofSpace X := by
  refine ⟨?_⟩
  refine isLindelof_iff_countable_subcover.2 fun {ι} U hUo hcov ↦ ?_
  obtain ⟨𝒱, ⟨h𝒱o, h𝒱c⟩, href, hsf⟩ := StronglyParacompactSpace.exists_refinement
    (range U) ⟨by rintro _ ⟨i, rfl⟩; exact hUo i, by
      apply eq_univ_of_forall
      intro x
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (mem_univ x))
      exact ⟨U i, mem_range_self i, hi⟩⟩
  -- the family `𝒱` is countable
  have hcount : 𝒱.Countable := by
    by_cases hne : ∃ V₀ ∈ 𝒱, V₀.Nonempty
    · obtain ⟨V₀, hV₀, hV₀ne⟩ := hne
      let R : Set X → Set X → Prop := fun V W ↦ W ∈ 𝒱 ∧ (V ∩ W).Nonempty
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
          refine union_subset ih (iUnion₂_subset fun V _ ↦ fun W hW ↦ hW.1)
      have hTfin : ∀ n, (T n).Finite := by
        intro n
        induction n with
        | zero => simp [hT0]
        | succ n ih =>
          rw [hTs]
          exact ih.union (ih.biUnion fun V hV ↦ hsf V (hTsub n hV))
      let 𝒲 : Set (Set X) := ⋃ n, T n
      have h𝒲c : 𝒲.Countable := countable_iUnion fun n ↦ (hTfin n).countable
      have h𝒲sub : 𝒲 ⊆ 𝒱 := iUnion_subset hTsub
      have hclosed : ∀ V ∈ 𝒲, ∀ W ∈ 𝒱, (V ∩ W).Nonempty → W ∈ 𝒲 := by
        intro V hV W hW hVW
        obtain ⟨n, hn⟩ := mem_iUnion.1 hV
        refine mem_iUnion.2 ⟨n + 1, ?_⟩
        rw [hTs]
        exact Or.inr (mem_biUnion hn ⟨hW, hVW⟩)
      have hAo : IsOpen (⋃₀ 𝒲) := isOpen_sUnion fun V hV ↦ h𝒱o V (h𝒲sub hV)
      have hAc : IsClosed (⋃₀ 𝒲) := by
        rw [← isOpen_compl_iff]
        have : (⋃₀ 𝒲)ᶜ = ⋃₀ (𝒱 \ 𝒲) := by
          ext x
          simp only [mem_compl_iff, mem_sUnion, Set.mem_sdiff]
          constructor
          · intro hx
            obtain ⟨V, hV, hxV⟩ : x ∈ ⋃₀ 𝒱 := by rw [h𝒱c]; trivial
            exact ⟨V, ⟨hV, fun hV𝒲 ↦ hx ⟨V, hV𝒲, hxV⟩⟩, hxV⟩
          · rintro ⟨V, ⟨hV, hV𝒲⟩, hxV⟩ ⟨W, hW, hxW⟩
            exact hV𝒲 (hclosed W hW V hV ⟨x, hxW, hxV⟩)
        rw [this]
        exact isOpen_sUnion fun V hV ↦ h𝒱o V hV.1
      have hAne : (⋃₀ 𝒲).Nonempty := by
        obtain ⟨x, hx⟩ := hV₀ne
        exact ⟨x, V₀, mem_iUnion.2 ⟨0, by simp [hT0]⟩, hx⟩
      have hAu : ⋃₀ 𝒲 = univ :=
        IsClopen.eq_univ ⟨hAc, hAo⟩ hAne
      refine (h𝒲c.union (countable_singleton ∅)).mono fun V hV ↦ ?_
      by_cases hVe : V = ∅
      · exact Or.inr hVe
      · obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.1 hVe
        have : x ∈ ⋃₀ 𝒲 := by rw [hAu]; trivial
        obtain ⟨W, hW, hxW⟩ := this
        exact Or.inl (hclosed W hW V hV ⟨x, hxW, hx⟩)
    · push Not at hne
      refine (countable_singleton (∅ : Set X)).mono fun V hV ↦ ?_
      exact hne V hV
  -- choose indices
  have : ∀ V : 𝒱, ∃ i, V.1 ⊆ U i := by
    rintro ⟨V, hV⟩
    obtain ⟨_, ⟨i, rfl⟩, hVi⟩ := href V hV
    exact ⟨i, hVi⟩
  choose f hf using this
  refine ⟨range f, haveI := hcount.to_subtype; countable_range f, fun x _ ↦ ?_⟩
  obtain ⟨V, hV, hxV⟩ : x ∈ ⋃₀ 𝒱 := by rw [h𝒱c]; trivial
  exact mem_biUnion (mem_range_self (⟨V, hV⟩ : 𝒱)) (hf ⟨V, hV⟩ hxV)

end PiBase
