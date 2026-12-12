module

public import Mathlib
public import PiBase.Properties.MengerSpace
public import PiBase.Properties.OmegaMengerSpace

/-!
# T000362: $\omega$-Menger ⇒ Menger
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $\omega$-Menger ⇒ Menger -/
@[pibase topology T000362]
theorem mengerSpace_of_omegaMengerSpace (X : Type*) [TopologicalSpace X] [OmegaMengerSpace X] :
    MengerSpace X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  have hopen : ∀ n, ∀ U ∈ 𝒰 n, IsOpen U := fun n ↦ (h𝒰 n).1
  -- finite unions of members of `𝒰 n`
  let 𝒲 : ℕ → Set (Set X) := fun n ↦ {W | ∃ 𝒮 ⊆ 𝒰 n, 𝒮.Finite ∧ W = ⋃₀ 𝒮}
  by_cases hB : ∃ n, univ ∈ 𝒲 n
  · obtain ⟨n, 𝒮, h𝒮, hfin, hu⟩ := hB
    refine ⟨fun k ↦ {V ∈ 𝒮 | k = n}, fun k ↦ ⟨?_, hfin.subset (sep_subset _ _)⟩, ?_, ?_⟩
    · rintro V ⟨hV, rfl⟩
      exact h𝒮 hV
    · intro V hV
      obtain ⟨k, hV', -⟩ := mem_iUnion.1 hV
      exact hopen _ _ (h𝒮 hV')
    · refine eq_univ_of_forall fun x ↦ ?_
      obtain ⟨V, hV, hx⟩ := mem_sUnion.1 (hu ▸ mem_univ x)
      exact mem_sUnion.2 ⟨V, mem_iUnion.2 ⟨n, hV, rfl⟩, hx⟩
  push Not at hB
  have hu : ∀ n x, ∃ U ∈ 𝒰 n, x ∈ U := fun n x ↦ mem_sUnion.1 ((h𝒰 n).2.symm ▸ mem_univ x)
  choose u hu𝒰 hxu using hu
  have hω : ∀ n, IsOmegaCover (𝒲 n) := fun n ↦ by
    refine ⟨?_, hB n, fun F hF ↦ ⟨_, ⟨u n '' F, ?_, hF.image _, rfl⟩, fun x hx ↦ ?_⟩⟩
    · rintro _ ⟨𝒮, h𝒮, -, rfl⟩
      exact isOpen_sUnion fun U hU ↦ hopen n U (h𝒮 hU)
    · rintro _ ⟨x, -, rfl⟩
      exact hu𝒰 n x
    · exact mem_sUnion.2 ⟨u n x, mem_image_of_mem _ hx, hxu n x⟩
  obtain ⟨𝒮', h𝒮', hω'⟩ := OmegaMengerSpace.selection 𝒲 hω
  have hp : ∀ n W, ∃ 𝒮 : Set (Set X), W ∈ 𝒲 n → 𝒮 ⊆ 𝒰 n ∧ 𝒮.Finite ∧ W = ⋃₀ 𝒮 := by
    intro n W
    by_cases hW : W ∈ 𝒲 n
    · obtain ⟨𝒮, h𝒮⟩ := hW
      exact ⟨𝒮, fun _ ↦ h𝒮⟩
    · exact ⟨∅, fun h ↦ (hW h).elim⟩
  choose 𝒯 h𝒯 using hp
  refine ⟨fun n ↦ ⋃ W ∈ 𝒮' n, 𝒯 n W, fun n ↦ ⟨iUnion₂_subset fun W hW ↦
    (h𝒯 n W ((h𝒮' n).1 hW)).1, (h𝒮' n).2.biUnion fun W hW ↦ (h𝒯 n W ((h𝒮' n).1 hW)).2.1⟩,
    ?_, ?_⟩
  · intro V hV
    obtain ⟨n, hV⟩ := mem_iUnion.1 hV
    obtain ⟨W, hW, hV⟩ := mem_iUnion₂.1 hV
    exact hopen n V ((h𝒯 n W ((h𝒮' n).1 hW)).1 hV)
  · refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨W, hW, hxW⟩ := hω'.2.2 {x} (finite_singleton x)
    obtain ⟨n, hWn⟩ := mem_iUnion.1 hW
    have hx : x ∈ ⋃₀ 𝒯 n W := (h𝒯 n W ((h𝒮' n).1 hWn)).2.2 ▸ hxW rfl
    obtain ⟨V, hV, hxV⟩ := mem_sUnion.1 hx
    exact mem_sUnion.2 ⟨V, mem_iUnion.2 ⟨n, mem_iUnion₂.2 ⟨W, hWn, hV⟩⟩, hxV⟩

end PiBase
