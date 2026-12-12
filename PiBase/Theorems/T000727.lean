module

public import Mathlib
public import PiBase.Properties.MarkovKMengerSpace
public import PiBase.Properties.MarkovMengerSpace

/-!
# T000727: Markov $k$-Menger ⇒ Markov Menger
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Markov $k$-Menger ⇒ Markov Menger -/
@[pibase topology T000727]
theorem markovMengerSpace_of_markovKMengerSpace (X : Type*) [TopologicalSpace X]
    [MarkovKMengerSpace X] :
    MarkovMengerSpace X := by
  classical
  obtain ⟨σ, hσ, hwin⟩ := MarkovKMengerSpace.winning (X := X)
  let W : Set (Set X) → Set (Set X) := fun 𝒰 => {S | ∃ 𝒱 ⊆ 𝒰, 𝒱.Finite ∧ ⋃₀ 𝒱 = S}
  have hf : ∀ (𝒰 : Set (Set X)) (S : Set X), ∃ 𝒱 : Set (Set X),
      S ∈ W 𝒰 → 𝒱 ⊆ 𝒰 ∧ 𝒱.Finite ∧ ⋃₀ 𝒱 = S := by
    intro 𝒰 S
    by_cases h : S ∈ W 𝒰
    · obtain ⟨𝒱, h1, h2, h3⟩ := h
      exact ⟨𝒱, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose f hf using hf
  refine ⟨fun n 𝒰 => if ∃ 𝒱 ⊆ 𝒰, 𝒱.Finite ∧ ⋃₀ 𝒱 = univ then f 𝒰 univ
    else ⋃ S ∈ σ n (W 𝒰), f 𝒰 S, ?_, ?_⟩
  · intro n 𝒰
    dsimp only
    split_ifs with h
    · obtain ⟨𝒱, h1, h2, h3⟩ := h
      have := hf 𝒰 univ ⟨𝒱, h1, h2, h3⟩
      exact ⟨this.1, this.2.1⟩
    · refine ⟨?_, ?_⟩
      · intro V hV
        simp only [mem_iUnion] at hV
        obtain ⟨S, hS, hV⟩ := hV
        have hSW : S ∈ W 𝒰 := (hσ n (W 𝒰)).1 hS
        exact (hf 𝒰 S hSW).1 hV
      · refine ((hσ n (W 𝒰)).2).biUnion fun S hS => ?_
        exact (hf 𝒰 S ((hσ n (W 𝒰)).1 hS)).2.1
  · intro 𝒰 h𝒰
    have hsub : ∀ m, ∀ V ∈ (if ∃ 𝒱 ⊆ 𝒰 m, 𝒱.Finite ∧ ⋃₀ 𝒱 = univ then f (𝒰 m) univ
        else ⋃ S ∈ σ m (W (𝒰 m)), f (𝒰 m) S), V ∈ 𝒰 m := by
      intro m V hV
      split_ifs at hV with h
      · exact (hf _ univ h).1 hV
      · simp only [mem_iUnion] at hV
        obtain ⟨S, hS, hV⟩ := hV
        exact (hf _ S ((hσ m _).1 hS)).1 hV
    refine ⟨fun V hV => ?_, ?_⟩
    · simp only [mem_iUnion] at hV
      obtain ⟨m, hV⟩ := hV
      exact (h𝒰 m).1 _ (hsub m _ hV)
    by_cases hs : ∃ n, ∃ 𝒱 ⊆ 𝒰 n, 𝒱.Finite ∧ ⋃₀ 𝒱 = univ
    · obtain ⟨n, hn⟩ := hs
      have hn' := hf (𝒰 n) univ hn
      refine eq_univ_of_forall fun x => ?_
      have : x ∈ ⋃₀ f (𝒰 n) univ := by rw [hn'.2.2]; trivial
      obtain ⟨V, hV, hxV⟩ := this
      refine ⟨V, mem_iUnion.2 ⟨n, ?_⟩, hxV⟩
      dsimp only
      rw [if_pos hn]
      exact hV
    · have hs' : ∀ n, ¬ ∃ 𝒱 ⊆ 𝒰 n, 𝒱.Finite ∧ ⋃₀ 𝒱 = univ := fun n h => hs ⟨n, h⟩
      have hk : ∀ n, W (𝒰 n) ∈ {𝒰 : Set (Set X) | IsKCover 𝒰} := by
        intro n
        obtain ⟨hopen, hcov⟩ := h𝒰 n
        refine ⟨?_, ?_, ?_⟩
        · rintro S ⟨𝒱, h1, h2, rfl⟩
          exact isOpen_sUnion fun U hU => hopen U (h1 hU)
        · rintro ⟨𝒱, h1, h2, h3⟩
          exact hs' n ⟨𝒱, h1, h2, h3⟩
        · intro K hK
          obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun U : 𝒰 n => U.1)
            (fun U => hopen U U.2) (by
              intro x _
              have : x ∈ ⋃₀ 𝒰 n := by rw [hcov]; trivial
              obtain ⟨U, hU, hxU⟩ := this
              exact mem_iUnion.2 ⟨⟨U, hU⟩, hxU⟩)
          refine ⟨⋃₀ ((fun U : 𝒰 n => U.1) '' (t : Set (𝒰 n))), ⟨_, ?_, ?_, rfl⟩, ?_⟩
          · rintro _ ⟨U, _, rfl⟩; exact U.2
          · exact (t.finite_toSet).image _
          · intro x hx
            have := ht hx
            simp only [mem_iUnion] at this
            obtain ⟨U, hU, hxU⟩ := this
            exact ⟨U.1, ⟨U, hU, rfl⟩, hxU⟩
      have hw := hwin (fun n => W (𝒰 n)) hk
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨S, hS, hxS⟩ := hw.2.2 {x} isCompact_singleton
      obtain ⟨n, hn⟩ := mem_iUnion.1 hS
      have hSW : S ∈ W (𝒰 n) := (hσ n _).1 hn
      have : x ∈ ⋃₀ f (𝒰 n) S := by rw [(hf _ S hSW).2.2]; exact hxS rfl
      obtain ⟨V, hV, hxV⟩ := this
      refine ⟨V, mem_iUnion.2 ⟨n, ?_⟩, hxV⟩
      dsimp only
      rw [if_neg (hs' n)]
      exact mem_iUnion₂.2 ⟨S, hn, hV⟩

end PiBase
