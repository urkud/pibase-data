module

public import Mathlib
public import PiBase.Properties.KMengerSpace
public import PiBase.Properties.OmegaMengerSpace
public import PiBase.Lemmas.OmegaCover

/-!
# T000375: $k$-Menger ⇒ $\omega$-Menger
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $k$-Menger ⇒ $\omega$-Menger -/
@[pibase topology T000375]
theorem omegaMengerSpace_of_kMengerSpace (X : Type*) [TopologicalSpace X] [KMengerSpace X] :
    OmegaMengerSpace X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  -- For each `m`, use the rounds `Nat.pair m j` to catch all `m`-tuples.
  have hm : ∀ m, ∃ 𝒱 : ℕ → Set (Set X), (∀ j, 𝒱 j ⊆ 𝒰 (Nat.pair m j) ∧ (𝒱 j).Finite) ∧
      ∀ f : Fin m → X, ∃ j, ∃ U ∈ 𝒱 j, range f ⊆ U := by
    intro m
    by_cases hu : ∃ j, univ ∈ tupleCover (𝒰 (Nat.pair m j)) m
    · obtain ⟨j, -, 𝒮, h𝒮, hfin, hS⟩ := hu
      refine ⟨fun k ↦ {U ∈ 𝒮 | k = j}, fun k ↦ ⟨?_, hfin.subset (sep_subset _ _)⟩, fun f ↦ ?_⟩
      · rintro U ⟨hU, rfl⟩
        exact h𝒮 hU
      · obtain ⟨U, hU, hfU⟩ := hS f (subset_univ _)
        exact ⟨j, U, ⟨hU, rfl⟩, hfU⟩
    push Not at hu
    obtain ⟨𝒲, h𝒲, hk⟩ := KMengerSpace.selection
      (fun j ↦ tupleCover (𝒰 (Nat.pair m j)) m) fun j ↦ isKCover_tupleCover (h𝒰 _) m (hu j)
    have hp : ∀ j W, ∃ 𝒮 : Set (Set X), W ∈ tupleCover (𝒰 (Nat.pair m j)) m →
        𝒮 ⊆ 𝒰 (Nat.pair m j) ∧ 𝒮.Finite ∧
        ∀ f : Fin m → X, range f ⊆ W → ∃ U ∈ 𝒮, range f ⊆ U := by
      intro j W
      by_cases hW : W ∈ tupleCover (𝒰 (Nat.pair m j)) m
      · obtain ⟨-, 𝒮, h⟩ := hW
        exact ⟨𝒮, fun _ ↦ h⟩
      · exact ⟨∅, fun h ↦ (hW h).elim⟩
    choose 𝒮 h𝒮 using hp
    refine ⟨fun j ↦ ⋃ W ∈ 𝒲 j, 𝒮 j W, fun j ↦ ⟨iUnion₂_subset fun W hW ↦
      (h𝒮 j W ((h𝒲 j).1 hW)).1, (h𝒲 j).2.biUnion fun W hW ↦ (h𝒮 j W ((h𝒲 j).1 hW)).2.1⟩,
      fun f ↦ ?_⟩
    obtain ⟨W, hW, hfW⟩ := hk.2.2 _ (finite_range f).isCompact
    obtain ⟨j, hWj⟩ := mem_iUnion.1 hW
    obtain ⟨U, hU, hfU⟩ := (h𝒮 j W ((h𝒲 j).1 hWj)).2.2 f hfW
    exact ⟨j, U, mem_iUnion₂.2 ⟨W, hWj, hU⟩, hfU⟩
  choose 𝒱 h𝒱 hf using hm
  have hsub : ∀ n, 𝒱 (Nat.unpair n).1 (Nat.unpair n).2 ⊆ 𝒰 n := fun n ↦ by
    simpa using (h𝒱 (Nat.unpair n).1 (Nat.unpair n).2).1
  refine ⟨fun n ↦ 𝒱 (Nat.unpair n).1 (Nat.unpair n).2, fun n ↦ ⟨hsub n, (h𝒱 _ _).2⟩,
    ?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨n, hn⟩ := mem_iUnion.1 hU
    exact (h𝒰 n).1 U (hsub n hn)
  · intro hU
    obtain ⟨n, hn⟩ := mem_iUnion.1 hU
    exact (h𝒰 n).2.1 (hsub n hn)
  · intro F hF
    obtain ⟨m, f, rfl⟩ := hF.fin_embedding
    obtain ⟨j, U, hU, hfU⟩ := hf m f
    exact ⟨U, mem_iUnion.2 ⟨Nat.pair m j, by simpa using hU⟩, hfU⟩

end PiBase
