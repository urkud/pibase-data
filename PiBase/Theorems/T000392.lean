module

public import Mathlib
public import PiBase.Properties.HemicompactSpace
public import PiBase.Properties.MarkovKMengerSpace

/-!
# T000392: Regular ∧ Markov $k$-Menger ⇒ Hemicompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Regular ∧ Markov $k$-Menger ⇒ Hemicompact -/
@[pibase topology T000392]
theorem hemicompactSpace_of_regularSpace_of_markovKMengerSpace (X : Type*) [TopologicalSpace X]
    [RegularSpace X] [MarkovKMengerSpace X] :
    HemicompactSpace X := by
  classical
  obtain ⟨σ, hσ, hwin⟩ := MarkovKMengerSpace.winning (X := X)
  -- `A n` is the union of the compact sets that `σ n` always covers by one member
  let A : ℕ → Set X := fun n ↦
    ⋃₀ {C | IsCompact C ∧ ∀ 𝒰 : Set (Set X), IsKCover 𝒰 → ∃ V ∈ σ n 𝒰, C ⊆ V}
  refine ⟨fun n ↦ closure (A n), fun n ↦ ?_, fun C hC ↦ ?_⟩
  · refine isCompact_of_finite_subcover fun {ι} U hUo hcov ↦ ?_
    let D : Set (Set X) := {V | IsOpen V ∧ ∃ i, closure V ⊆ U i}
    let B : Set (Set X) := insert (closure (A n))ᶜ D
    have hBo : ∀ V ∈ B, IsOpen V := by
      rintro V (rfl | ⟨hV, -⟩)
      exacts [isClosed_closure.isOpen_compl, hV]
    have hBcov : ∀ x, ∃ V ∈ B, x ∈ V := by
      intro x
      by_cases hx : x ∈ closure (A n)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
        obtain ⟨t, ht, htc, htU⟩ := exists_mem_nhds_isClosed_subset ((hUo i).mem_nhds hi)
        exact ⟨interior t, Or.inr ⟨isOpen_interior, i,
          (closure_minimal interior_subset htc).trans htU⟩, mem_interior_iff_mem_nhds.2 ht⟩
      · exact ⟨_, Or.inl rfl, hx⟩
    have hkey : ∀ T ⊆ B, T.Finite → A n ⊆ ⋃₀ T →
        ∃ s : Finset ι, closure (A n) ⊆ ⋃ i ∈ s, U i := by
      intro T hTB hTf hAT
      have hT' : ∀ V : (T ∩ D : Set (Set X)), ∃ i, closure (V : Set X) ⊆ U i :=
        fun V ↦ V.2.2.2
      choose g hg using hT'
      have : Finite (T ∩ D : Set (Set X)) := (hTf.subset inter_subset_left).to_subtype
      have := Fintype.ofFinite (T ∩ D : Set (Set X))
      refine ⟨Finset.univ.image g, ?_⟩
      have hAD : A n ⊆ ⋃₀ (T ∩ D) := by
        intro x hx
        obtain ⟨V, hVT, hxV⟩ := mem_sUnion.1 (hAT hx)
        rcases hTB hVT with rfl | hVD
        · exact absurd (subset_closure hx) hxV
        · exact mem_sUnion.2 ⟨V, ⟨hVT, hVD⟩, hxV⟩
      refine (closure_mono hAD).trans ?_
      rw [sUnion_eq_iUnion, closure_iUnion_of_finite]
      refine iUnion_subset fun V ↦ (hg V).trans ?_
      exact subset_biUnion_of_mem (u := U) (Finset.mem_image_of_mem g (Finset.mem_univ V))
    by_cases huniv : ∃ T ⊆ B, T.Finite ∧ ⋃₀ T = univ
    · obtain ⟨T, hTB, hTf, hT⟩ := huniv
      exact hkey T hTB hTf (hT ▸ subset_univ _)
    push Not at huniv
    let 𝒰 : Set (Set X) := {W | ∃ T ⊆ B, T.Finite ∧ W = ⋃₀ T}
    have h𝒰 : IsKCover 𝒰 := by
      refine ⟨?_, ?_, fun K hK ↦ ?_⟩
      · rintro _ ⟨T, hTB, -, rfl⟩
        exact isOpen_sUnion fun V hV ↦ hBo V (hTB hV)
      · rintro ⟨T, hTB, hTf, hT⟩
        exact huniv T hTB hTf hT.symm
      · obtain ⟨T, hTB, hTf, hKT⟩ := hK.elim_finite_subcover_image (b := B) (c := id) hBo
          fun x _ ↦ by
            obtain ⟨V, hV, hxV⟩ := hBcov x
            exact mem_biUnion hV hxV
        exact ⟨⋃₀ T, ⟨T, hTB, hTf, rfl⟩, by rwa [sUnion_eq_biUnion]⟩
    obtain ⟨hσ𝒰, hσf⟩ := hσ n 𝒰
    have hT : ∀ W : σ n 𝒰, ∃ T ⊆ B, T.Finite ∧ (W : Set X) = ⋃₀ T := fun W ↦ hσ𝒰 W.2
    choose T hTB hTf hTW using hT
    have : Finite (σ n 𝒰) := hσf.to_subtype
    refine hkey (⋃ W, T W) (iUnion_subset hTB) (finite_iUnion hTf) ?_
    rintro x ⟨C, ⟨-, hCσ⟩, hxC⟩
    obtain ⟨V, hV, hCV⟩ := hCσ 𝒰 h𝒰
    have : x ∈ ⋃₀ T ⟨V, hV⟩ := by
      rw [← hTW ⟨V, hV⟩]
      exact hCV hxC
    obtain ⟨Y, hY, hxY⟩ := mem_sUnion.1 this
    exact mem_sUnion.2 ⟨Y, mem_iUnion.2 ⟨⟨V, hV⟩, hY⟩, hxY⟩
  · by_contra! h
    have h' : ∀ n, ∃ 𝒰 : Set (Set X), IsKCover 𝒰 ∧ ∀ V ∈ σ n 𝒰, ¬ C ⊆ V := by
      intro n
      by_contra! h''
      exact h n fun x hx ↦ subset_closure (mem_sUnion.2 ⟨C, ⟨hC, h''⟩, hx⟩)
    choose 𝒰 h𝒰 h𝒰C using h'
    obtain ⟨-, -, hk⟩ := hwin 𝒰 h𝒰
    obtain ⟨V, hV, hCV⟩ := hk C hC
    obtain ⟨n, hn⟩ := mem_iUnion.1 hV
    exact h𝒰C n V hn hCV

end PiBase
