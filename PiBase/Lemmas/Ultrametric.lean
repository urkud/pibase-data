module

public import Mathlib
public import PiBase.Properties.Common

/-!
# Ultrametric spaces are ultraparacompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Metric

namespace PiBase

section

variable {X : Type*} [MetricSpace X]

/-- In an ultrametric space, a ball is the ball around each of its points. -/
lemma ultrametric_ball_eq (hult : ∀ x y z : X, dist x z ≤ max (dist x y) (dist y z))
    {x z : X} {r : ℝ} (h : z ∈ ball x r) : ball x r = ball z r := by
  rw [mem_ball] at h
  have h' : dist x z < r := by rwa [dist_comm]
  ext y
  simp only [mem_ball]
  constructor
  · intro hy
    exact (hult y x z).trans_lt (max_lt hy h')
  · intro hy
    exact (hult y z x).trans_lt (max_lt hy h)

/-- Every open cover of an ultrametric space has an open partition refinement. -/
lemma ultrametric_exists_partition_refinement
    (hult : ∀ x y z : X, dist x z ≤ max (dist x y) (dist y z))
    (𝒰 : Set (Set X)) (h𝒰 : IsOpenSetCover 𝒰) :
    ∃ 𝒱, IsOpenSetCover 𝒱 ∧ Refines 𝒱 𝒰 ∧ 𝒱.PairwiseDisjoint id := by
  classical
  have hgood : ∀ x : X, ∃ k : ℕ, ∃ U ∈ 𝒰, ball x ((1 / 2 : ℝ) ^ k) ⊆ U := by
    intro x
    have : x ∈ ⋃₀ 𝒰 := by rw [h𝒰.2]; trivial
    obtain ⟨U, hU, hxU⟩ := this
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (h𝒰.1 U hU) x hxU
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨k, U, hU, (ball_subset_ball hk.le).trans hb⟩
  let P : X → ℕ → Prop := fun x k => ∃ U ∈ 𝒰, ball x ((1 / 2 : ℝ) ^ k) ⊆ U
  let κ : X → ℕ := fun x => Nat.find (hgood x)
  have hκ : ∀ x, P x (κ x) := fun x => Nat.find_spec (hgood x)
  have hκmin : ∀ x k, P x k → κ x ≤ k := fun x k hk => Nat.find_min' (hgood x) hk
  let B : X → Set X := fun x => ball x ((1 / 2 : ℝ) ^ κ x)
  have hmono : ∀ {k l : ℕ}, k ≤ l → (1 / 2 : ℝ) ^ l ≤ (1 / 2 : ℝ) ^ k := fun {k l} h =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have hκeq : ∀ x z, z ∈ B x → κ z = κ x := by
    intro x z hz
    have hz' : ball x ((1 / 2 : ℝ) ^ κ x) = ball z ((1 / 2 : ℝ) ^ κ x) :=
      ultrametric_ball_eq hult hz
    apply le_antisymm
    · apply hκmin
      obtain ⟨U, hU, hUs⟩ := hκ x
      exact ⟨U, hU, hz' ▸ hUs⟩
    · by_contra hlt
      push Not at hlt
      have hxz : x ∈ ball z ((1 / 2 : ℝ) ^ κ z) := by
        rw [mem_ball] at hz ⊢
        rw [dist_comm]
        exact hz.trans_le (hmono hlt.le)
      have : ball z ((1 / 2 : ℝ) ^ κ z) = ball x ((1 / 2 : ℝ) ^ κ z) :=
        ultrametric_ball_eq hult hxz
      have h2 := hκmin x (κ z) (by
        obtain ⟨U, hU, hUs⟩ := hκ z
        exact ⟨U, hU, this ▸ hUs⟩)
      omega
  refine ⟨range B, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩; exact isOpen_ball
  · rw [eq_univ_iff_forall]
    intro x
    exact ⟨B x, ⟨x, rfl⟩, mem_ball_self (by positivity)⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨U, hU, hUs⟩ := hκ x
    exact ⟨U, hU, hUs⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    rw [Function.onFun, disjoint_left]
    intro z hzx hzy
    apply hne
    have h1 := hκeq x z hzx
    have h2 := hκeq y z hzy
    have e1 : B x = B z := by
      simp only [B]; rw [h1]; exact ultrametric_ball_eq hult hzx
    have e2 : B y = B z := by
      simp only [B]; rw [h2]; exact ultrametric_ball_eq hult hzy
    rw [e1, e2]

end

end PiBase
