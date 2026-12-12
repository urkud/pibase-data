module

public import Mathlib
public import PiBase.Properties.OmegaRothbergerSpace
public import PiBase.Properties.RothbergerSpace

/-!
# T000361: $\omega$-Rothberger ⇒ Rothberger
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $\omega$-Rothberger ⇒ Rothberger -/
@[pibase topology T000361]
theorem rothbergerSpace_of_omegaRothbergerSpace (X : Type*) [TopologicalSpace X]
    [OmegaRothbergerSpace X] :
    RothbergerSpace X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  have hu : ∀ n x, ∃ U ∈ 𝒰 n, x ∈ U := fun n x ↦ mem_sUnion.1 ((h𝒰 n).2.symm ▸ mem_univ x)
  choose u hu𝒰 hxu using hu
  have hopen : ∀ n, ∀ U ∈ 𝒰 n, IsOpen U := fun n ↦ (h𝒰 n).1
  -- the finite unions of members of the covers in row `k`
  let 𝒲 : ℕ → Set (Set X) := fun k ↦ {W | ∃ m : ℕ, ∃ c : ℕ → Set X,
    (∀ j < m, c j ∈ 𝒰 (Nat.pair k j)) ∧ W = ⋃ j, ⋃ (_ : j < m), c j}
  by_cases hB : ∃ k, univ ∈ 𝒲 k
  · obtain ⟨k, m, c, hc, hcU⟩ := hB
    refine ⟨fun n ↦ {V | ∃ j < m, n = Nat.pair k j ∧ V = c j}, fun n ↦ ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro _ ⟨j, hj, rfl, rfl⟩
      exact hc j hj
    · rintro _ ⟨j, -, rfl, rfl⟩ _ ⟨j', -, hjj, rfl⟩
      rw [(Nat.pair_eq_pair.1 hjj).2]
    · rintro V hV
      obtain ⟨n, j, hj, rfl, rfl⟩ := mem_iUnion.1 hV
      exact hc j hj |> hopen _ _
    · refine eq_univ_of_forall fun x ↦ ?_
      have : x ∈ ⋃ j, ⋃ (_ : j < m), c j := hcU ▸ mem_univ x
      obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 this
      exact mem_sUnion.2 ⟨c j, mem_iUnion.2 ⟨Nat.pair k j, j, hj, rfl, rfl⟩, hx⟩
  push Not at hB
  have hω : ∀ k, IsOmegaCover (𝒲 k) := fun k ↦ by
    refine ⟨?_, hB k, fun F hF ↦ ?_⟩
    · rintro _ ⟨m, c, hc, rfl⟩
      exact isOpen_iUnion fun j ↦ isOpen_iUnion fun hj ↦ hopen _ _ (hc j hj)
    · obtain ⟨m, f, hf⟩ := hF.fin_embedding
      classical
      let c : ℕ → Set X := fun j ↦ if h : j < m then u (Nat.pair k j) (f ⟨j, h⟩) else ∅
      refine ⟨_, ⟨m, c, fun j hj ↦ ?_, rfl⟩, ?_⟩
      · simp only [c, hj, ↓reduceDIte]
        exact hu𝒰 _ _
      · rw [← hf]
        rintro _ ⟨⟨j, hj⟩, rfl⟩
        exact mem_iUnion₂.2 ⟨j, hj, by simp only [c, hj, ↓reduceDIte]; exact hxu _ _⟩
  obtain ⟨𝒮, h𝒮, h𝒮ω⟩ := OmegaRothbergerSpace.selection 𝒲 hω
  have hp : ∀ k W, ∃ p : ℕ × (ℕ → Set X), W ∈ 𝒮 k →
      (∀ j < p.1, p.2 j ∈ 𝒰 (Nat.pair k j)) ∧ W = ⋃ j, ⋃ (_ : j < p.1), p.2 j := by
    intro k W
    by_cases hW : W ∈ 𝒮 k
    · obtain ⟨m, c, hc, rfl⟩ := (h𝒮 k).1 hW
      exact ⟨(m, c), fun _ ↦ ⟨hc, rfl⟩⟩
    · exact ⟨(0, fun _ ↦ ∅), fun h ↦ (hW h).elim⟩
  choose p hp using hp
  refine ⟨fun n ↦ {V | ∃ k j W, n = Nat.pair k j ∧ W ∈ 𝒮 k ∧ j < (p k W).1 ∧
    V = (p k W).2 j}, fun n ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨k, j, W, rfl, hW, hj, rfl⟩
    exact (hp k W hW).1 j hj
  · rintro _ ⟨k, j, W, rfl, hW, -, rfl⟩ _ ⟨k', j', W', hkj, hW', -, rfl⟩
    obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 hkj
    rw [(h𝒮 k).2 hW hW']
  · rintro V hV
    obtain ⟨n, k, j, W, rfl, hW, hj, rfl⟩ := mem_iUnion.1 hV
    exact hopen _ _ ((hp k W hW).1 j hj)
  · refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨W, hW, hxW⟩ := h𝒮ω.2.2 {x} (finite_singleton x)
    obtain ⟨k, hWk⟩ := mem_iUnion.1 hW
    rw [(hp k W hWk).2] at hxW
    obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 (hxW rfl)
    exact mem_sUnion.2 ⟨_, mem_iUnion.2 ⟨Nat.pair k j, k, j, W, rfl, hWk, hj, rfl⟩, hx⟩

end PiBase
