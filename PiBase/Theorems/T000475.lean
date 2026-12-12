module

public import Mathlib
public import PiBase.Properties.ProximalSpace
public import PiBase.Properties.WSpace

/-!
# T000475: Proximal ⇒ W-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Proximal ⇒ W-space -/
@[pibase topology T000475]
theorem wSpace_of_proximalSpace (X : Type*) [TopologicalSpace X] [ProximalSpace X] :
    WSpace X := by
  refine ⟨fun p ↦ ?_⟩
  obtain ⟨u, hu, σ, hσ, hwin⟩ := ProximalSpace.exists_strategy (X := X)
  subst hu
  let ilv : ∀ {k : ℕ} (n : ℕ), (Fin k → X) → Fin n → X := fun {k} n h i ↦
    if (i : ℕ) % 2 = 0 then p else if hi : (i : ℕ) / 2 < k then h ⟨_, hi⟩ else p
  refine ⟨fun k h ↦ {z | (p, z) ∈ σ (2 * k) (ilv (2 * k) h) ∧
      (z, p) ∈ σ (2 * k + 1) (ilv (2 * k + 1) h)},
    fun k h ↦ inter_mem (mem_nhds_left p (hσ _ _)) (mem_nhds_right p (hσ _ _)), fun y hy ↦ ?_⟩
  set x : ℕ → X := fun n ↦ if n % 2 = 0 then p else y (n / 2) with hxdef
  have hx : ∀ k n, n ≤ 2 * k + 1 → (fun i : Fin n ↦ x i) = ilv n (fun i : Fin k ↦ y i) := by
    intro k n hn
    funext i
    have := i.2
    simp only [x, ilv]
    split_ifs <;> first | rfl | omega
  have hev : ∀ k, x (2 * k) = p := fun k ↦ by simp [x]
  have hod : ∀ k, x (2 * k + 1) = y k := fun k ↦ by
    have h2 : (2 * k + 1) / 2 = k := by omega
    simp [x, h2]
  have hxs : ∀ n, (x n, x (n + 1)) ∈ σ n (fun i ↦ x i) := by
    intro n
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [hx k (2 * k) (by omega), hev, hod]
      exact (hy k).1
    · rw [hx k (2 * k + 1) le_rfl, hod, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, hev]
      exact (hy k).2
  rcases hwin x hxs with ⟨q, hq⟩ | hempty
  · have h1 : Tendsto (fun k ↦ x (2 * k + 1)) atTop (𝓝 q) :=
      hq.comp (strictMono_nat_of_lt_succ fun k ↦ by omega).tendsto_atTop
    have h0 : Tendsto (fun k ↦ x (2 * k)) atTop (𝓝 q) :=
      hq.comp (strictMono_nat_of_lt_succ fun k ↦ by omega).tendsto_atTop
    simp only [hod] at h1
    simp only [hev] at h0
    have hpq : p ⤳ q := specializes_iff_pure.2 (by rwa [Tendsto, Filter.map_const] at h0)
    exact h1.mono_right hpq.symm
  · refine absurd hempty (Nonempty.ne_empty ⟨p, mem_iInter.2 fun n ↦ ?_⟩)
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · simp only [mem_ofPred_eq, hev]
      exact refl_mem_uniformity (hσ _ _)
    · simp only [mem_ofPred_eq, hod]
      rw [hx k (2 * k + 1) le_rfl]
      exact (hy k).2


end PiBase
