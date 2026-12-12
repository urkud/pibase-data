module

public import Mathlib
public import PiBase.Properties.RothbergerSpace

/-!
# A space mapping continuously onto a set of positive measure is not Rothberger
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- If a continuous real function on `X` has `[0, 1]` in its range, then `X` is not Rothberger. -/
theorem not_rothbergerSpace_of_Icc_subset_range {X : Type*} [TopologicalSpace X] (f : C(X, ℝ))
    (hf : Icc (0 : ℝ) 1 ⊆ range f) : ¬RothbergerSpace X := by
  rintro ⟨h⟩
  let 𝒰 : ℕ → Set (Set X) := fun n ↦ range fun a : ℝ ↦ f ⁻¹' Ioo a (a + (1 / 2) ^ (n + 2))
  obtain ⟨𝒱, h𝒱, hcov⟩ := h 𝒰 fun n ↦ by
    have hpos := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n + 2)
    refine ⟨?_, eq_univ_of_forall fun p ↦ ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact isOpen_Ioo.preimage f.continuous
    · exact mem_sUnion.2 ⟨_, ⟨f p - (1 / 2) ^ (n + 2) / 2, rfl⟩,
        ⟨by linarith, by linarith⟩⟩
  have : ∀ n, ∃ a : ℝ, ⋃₀ 𝒱 n ⊆ f ⁻¹' Ioo a (a + (1 / 2) ^ (n + 2)) := fun n ↦ by
    rcases (h𝒱 n).2.eq_empty_or_singleton with he | ⟨U, hU⟩
    · exact ⟨0, by simp [he]⟩
    · obtain ⟨a, ha⟩ := (h𝒱 n).1 (hU ▸ mem_singleton U)
      exact ⟨a, by simp [hU, ← ha]⟩
  choose a ha using this
  have hsub : Icc (0 : ℝ) 1 ⊆ ⋃ n, Ioo (a n) (a n + (1 / 2) ^ (n + 2)) := fun r hr ↦ by
    obtain ⟨p, rfl⟩ := hf hr
    have := hcov.2 ▸ mem_univ p
    obtain ⟨U, hU, hpU⟩ := mem_sUnion.1 this
    obtain ⟨n, hn⟩ := mem_iUnion.1 hU
    exact mem_iUnion.2 ⟨n, ha n (mem_sUnion_of_mem hpU hn)⟩
  have := (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_iUnion_le
    (μ := MeasureTheory.volume) _)
  simp only [Real.volume_Ioo, add_sub_cancel_left, Real.volume_Icc, sub_zero] at this
  have h2 : ∑' n : ℕ, ENNReal.ofReal ((1 / 2) ^ (n + 2)) = 2⁻¹ := by
    simp_rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2), pow_add]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    rw [show ENNReal.ofReal (1 / 2) = 2⁻¹ by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp, ENNReal.one_sub_inv_two, inv_inv]
    rw [pow_two, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [h2] at this
  rw [ENNReal.ofReal_one] at this
  simp at this

end PiBase
