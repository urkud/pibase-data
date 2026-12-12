module

public import Mathlib
public import PiBase.Properties.CardinalityLtContinuum
public import PiBase.Properties.StronglyZeroDimensionalSpace

/-!
# T000300: Cardinality $\lt\mathfrak c$ ⇒ Strongly zero-dimensional
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase

/-- Cardinality $\lt\mathfrak c$ ⇒ Strongly zero-dimensional -/
@[pibase topology T000300]
theorem stronglyZeroDimensionalSpace_of_cardinalityLtContinuum (X : Type*) [TopologicalSpace X]
    [CardinalityLtContinuum X] :
    StronglyZeroDimensionalSpace X := by
  constructor
  intro f g hfg
  have hpos : ∀ x, 0 < |f x| + |g x| := by
    intro x
    by_contra! h
    have hf : f x = 0 := abs_eq_zero.1 (le_antisymm (by linarith [abs_nonneg (g x)])
      (abs_nonneg _))
    have hg : g x = 0 := abs_eq_zero.1 (le_antisymm (by linarith [abs_nonneg (f x)])
      (abs_nonneg _))
    exact hfg.notMem_of_mem_left (a := x) hf hg
  set φ : X → ℝ := fun x ↦ |f x| / (|f x| + |g x|)
  have hφ : Continuous φ := (continuous_abs.comp f.continuous).div
    ((continuous_abs.comp f.continuous).add (continuous_abs.comp g.continuous))
    fun x ↦ (hpos x).ne'
  obtain ⟨r, hr, hrφ⟩ : ∃ r ∈ Ioo (0 : ℝ) 1, r ∉ range φ := by
    by_contra! h
    have h1 := (mk_le_mk_of_subset h).trans_eq rfl
    have h2 := mk_range_le_lift (f := φ)
    rw [mk_Ioo_real zero_lt_one] at h1
    have h3 : lift.{u_1} 𝔠 ≤ lift.{0} #X := (lift_le.2 h1).trans h2
    simp only [lift_continuum, lift_uzero] at h3
    exact (CardinalityLtContinuum.lt (X := X)).not_ge h3
  have hne : ∀ x, φ x ≠ r := fun x hx ↦ hrφ ⟨x, hx⟩
  refine ⟨{x | φ x < r}, {x | r < φ x}, ⟨?_, isOpen_lt hφ continuous_const⟩,
    ⟨?_, isOpen_lt continuous_const hφ⟩, ?_, ?_, ?_⟩
  · have : {x | φ x < r} = {x | φ x ≤ r} := by
      ext x
      simp only [mem_ofPred_eq]
      exact ⟨le_of_lt, fun h ↦ h.lt_of_ne (hne x)⟩
    rw [this]
    exact isClosed_le hφ continuous_const
  · have : {x | r < φ x} = {x | r ≤ φ x} := by
      ext x
      simp only [mem_ofPred_eq]
      exact ⟨le_of_lt, fun h ↦ h.lt_of_ne (hne x).symm⟩
    rw [this]
    exact isClosed_le continuous_const hφ
  · intro x hx
    simp only [mem_preimage, mem_singleton_iff] at hx
    simp [φ, hx, hr.1]
  · intro x hx
    simp only [mem_preimage, mem_singleton_iff] at hx
    have hf : f x ≠ 0 := fun h ↦ hfg.notMem_of_mem_left (a := x) h hx
    simp [φ, hx, hr.2, div_self (abs_pos.2 hf).ne']
  · exact disjoint_left.2 fun x (h1 : φ x < r) (h2 : r < φ x) ↦ lt_asymm h1 h2

end PiBase
