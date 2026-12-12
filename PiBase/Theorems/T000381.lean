module

public import Mathlib
public import PiBase.Properties.HemicompactSpace
public import PiBase.Properties.MarkovKRothbergerSpace

/-!
# T000381: $R_0$ ∧ Markov $k$-Rothberger ⇒ Hemicompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $R_0$ ∧ Markov $k$-Rothberger ⇒ Hemicompact -/
@[pibase topology T000381]
theorem hemicompactSpace_of_r0Space_of_markovKRothbergerSpace (X : Type*) [TopologicalSpace X]
    [R0Space X] [MarkovKRothbergerSpace X] :
    HemicompactSpace X := by
  -- The `R₀` assumption is not needed.
  obtain ⟨σ, hσ, hw⟩ := MarkovKRothbergerSpace.winning (X := X)
  -- `D n` is the set of points covered by the move in round `n`, whatever the cover.
  let D : ℕ → Set X := fun n ↦ ⋂ (𝒰) (_ : IsKCover 𝒰), ⋃₀ σ n 𝒰
  have hCD : ∀ C, IsCompact C → ∃ n, C ⊆ D n := by
    intro C hC
    by_contra! h
    have : ∀ n, ∃ 𝒰, IsKCover 𝒰 ∧ ¬ C ⊆ ⋃₀ σ n 𝒰 := by
      intro n
      by_contra! h'
      exact h n (subset_iInter₂ h')
    choose 𝒰 h𝒰 hC𝒰 using this
    obtain ⟨V, hV, hCV⟩ := (hw 𝒰 h𝒰).2.2 C hC
    obtain ⟨n, hn⟩ := mem_iUnion.1 hV
    exact hC𝒰 n (hCV.trans (subset_sUnion_of_mem hn))
  have hD : ∀ n, ∃ K, IsCompact K ∧ D n ⊆ K := by
    intro n
    by_contra! h
    let 𝒰 := {V : Set X | IsOpen V ∧ ¬ D n ⊆ V}
    have h𝒰 : IsKCover 𝒰 := by
      refine ⟨fun V hV ↦ hV.1, fun hu ↦ hu.2 (subset_univ _), fun K hK ↦ ?_⟩
      have := h (nhdsKer K) (IsCompact.nhdsKer_iff.2 hK)
      rw [nhdsKer_def] at this
      simp only [subset_sInter_iff, not_forall] at this
      obtain ⟨t, ⟨ht, hKt⟩, hDt⟩ := this
      exact ⟨t, ⟨ht, hDt⟩, hKt⟩
    have hDsub : D n ⊆ ⋃₀ σ n 𝒰 := iInter₂_subset 𝒰 h𝒰
    rcases (hσ n 𝒰).2.eq_empty_or_singleton with he | ⟨V, hV⟩
    · exact h ∅ isCompact_empty (by simpa [he] using hDsub)
    · have hV𝒰 : V ∈ 𝒰 := (hσ n 𝒰).1 (hV ▸ mem_singleton V)
      exact hV𝒰.2 (by simpa [hV] using hDsub)
  choose K hK hDK using hD
  exact ⟨⟨K, hK, fun C hC ↦ (hCD C hC).imp fun n hn ↦ hn.trans (hDK n)⟩⟩

end PiBase
