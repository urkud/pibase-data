module

public import Mathlib

/-!
# Lemmas about open subsets of `ℝ`
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A nonempty open subset of `ℝ` is not covered by a countable set. -/
theorem exists_mem_isOpen_diff_of_countable {U N : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty)
    (hN : N.Countable) : ∃ y ∈ U, y ∉ N := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU x hx
  by_contra! h
  have hsub : Ioo (x - ε) (x + ε) ⊆ N := fun y hy ↦ by
    apply h y (hb _)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  have hc := hN.mono hsub
  simp at hc
  linarith

end PiBase
