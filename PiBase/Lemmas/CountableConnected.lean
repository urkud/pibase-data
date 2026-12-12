module

public import Mathlib

/-!
# Countable connected pseudometric spaces are indiscrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- In a pseudometric space, two points of a countable preconnected set are at distance `0`. -/
theorem dist_eq_zero_of_countable_isPreconnected {Y : Type*} [PseudoMetricSpace Y] {D : Set Y}
    (hD : D.Countable) (hc : IsPreconnected D) {a b : Y} (ha : a ∈ D) (hb : b ∈ D) :
    dist a b = 0 := by
  by_contra hne
  have hpos : 0 < dist a b := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
  have hpc : IsPreconnected ((fun y ↦ dist a y) '' D) :=
    hc.image _ (continuous_const.dist continuous_id).continuousOn
  have h0 : (0 : ℝ) ∈ (fun y ↦ dist a y) '' D := ⟨a, ha, dist_self a⟩
  have h1 : dist a b ∈ (fun y ↦ dist a y) '' D := ⟨b, hb, rfl⟩
  have hsub := hpc.Icc_subset h0 h1
  have hcount : (Icc (0 : ℝ) (dist a b)).Countable := (hD.image _).mono hsub
  have := Cardinal.mk_Icc_real hpos
  have h2 := hcount.le_aleph0
  rw [this] at h2
  exact absurd h2 (not_le.2 Cardinal.aleph0_lt_continuum)

end PiBase
