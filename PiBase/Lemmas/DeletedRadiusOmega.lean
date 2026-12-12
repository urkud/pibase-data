module

public import Mathlib
public import PiBase.Lemmas.DeletedRadius

/-!
# An `ω`-cover of `DeletedRadius` without a countable `ω`-subcover
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.DeletedRadius

/-- The set of `x` such that both `(x, 0)` and `(-x, 0)` lie in `U`. -/
def antiDiag (U : Set DeletedRadius) : Set ℝ := {x | toT (x, 0) ∈ U ∧ toT (-x, 0) ∈ U}

/-- Every finite set is contained in an open set with only finitely many antidiagonal pairs. -/
lemma exists_open_finite_antiDiag {F : Set DeletedRadius} (hF : F.Finite) :
    ∃ U : Set DeletedRadius, IsOpen U ∧ (antiDiag U).Finite ∧ F ⊆ U := by
  set pts : Set (ℝ × ℝ) := ofT '' F with hpts
  have hpf : pts.Finite := hF.image _
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ pp ∈ pts ×ˢ pts,
      (pp.1.2 ≠ 0 → ε ≤ |pp.1.2|) ∧
      (pp.1.2 = 0 → pp.2.2 = 0 → pp.1.1 + pp.2.1 ≠ 0 → ε ≤ |pp.1.1 + pp.2.1| / 2) := by
    rw [eventually_all_finite (hpf.prod hpf)]
    intro pp _
    refine Filter.Eventually.and ?_ ?_
    · by_cases h : pp.1.2 = 0
      · exact Filter.Eventually.of_forall fun ε h' ↦ absurd h h'
      · filter_upwards [Iic_mem_nhds (abs_pos.2 h)] with ε hε _ using hε
    · by_cases h : pp.1.1 + pp.2.1 = 0
      · exact Filter.Eventually.of_forall fun ε _ _ h' ↦ absurd h h'
      · have : 0 < |pp.1.1 + pp.2.1| / 2 := by positivity
        filter_upwards [Iic_mem_nhds this] with ε hε _ _ _ using hε
  obtain ⟨ε, hε0, hε⟩ := hev.exists_gt
  refine ⟨⋃ p ∈ pts, ofT ⁻¹' disc p ε, ?_, ?_, ?_⟩
  · exact isOpen_biUnion fun p _ ↦ isOpen_ofT_preimage_iff.2 (isOpen_disc hε0)
  · refine (hpf.image (fun p : ℝ × ℝ ↦ p.1)).subset ?_
    rintro x ⟨hx1, hx2⟩
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx1
    obtain ⟨p', hp', hxp'⟩ := mem_iUnion₂.1 hx2
    have hp0 : p.2 = 0 := by
      by_contra h
      have h1 := (hε (p, p') (mk_mem_prod hp hp')).1 h
      have h2 : (0 - p.2) ^ 2 < ε ^ 2 := by nlinarith [hxp.1, sq_nonneg (x - p.1)]
      have h3 : |p.2| < ε := by
        rw [← abs_neg]; simp only [zero_sub] at h2 ⊢
        exact abs_lt_of_sq_lt_sq (by simpa using h2) hε0.le
      linarith
    have hp0' : p'.2 = 0 := by
      by_contra h
      have h1 := (hε (p', p) (mk_mem_prod hp' hp)).1 h
      have h2 : (0 - p'.2) ^ 2 < ε ^ 2 := by nlinarith [hxp'.1, sq_nonneg (-x - p'.1)]
      have h3 : |p'.2| < ε := by
        rw [← abs_neg]; simp only [zero_sub] at h2 ⊢
        exact abs_lt_of_sq_lt_sq (by simpa using h2) hε0.le
      linarith
    have hx1' : x ≤ p.1 := by
      by_contra h
      exact hxp.2 ⟨by simpa using hp0.symm, not_le.1 h⟩
    have hx2' : -x ≤ p'.1 := by
      by_contra h
      exact hxp'.2 ⟨by simpa using hp0'.symm, not_le.1 h⟩
    have e1 : (x - p.1) ^ 2 < ε ^ 2 := by
      have := hxp.1; simp only [hp0] at this; nlinarith
    have e2 : (-x - p'.1) ^ 2 < ε ^ 2 := by
      have := hxp'.1; simp only [hp0'] at this; nlinarith
    have f1 : p.1 - x < ε := by
      have := abs_lt_of_sq_lt_sq e1 hε0.le
      rw [abs_lt] at this; linarith [this.1]
    have f2 : x + p'.1 < ε := by
      have := abs_lt_of_sq_lt_sq e2 hε0.le
      rw [abs_lt] at this; linarith [this.2]
    refine ⟨p, hp, ?_⟩
    by_cases hs : p.1 + p'.1 = 0
    · show p.1 = x
      linarith
    · exfalso
      have := (hε (p, p') (mk_mem_prod hp hp')).2 hp0 hp0' hs
      have h4 : 0 ≤ p.1 + p'.1 := by linarith
      rw [abs_of_nonneg h4] at this
      linarith
  · intro x hx
    exact mem_iUnion₂.2 ⟨ofT x, ⟨x, hx, rfl⟩, mem_disc_self hε0⟩

/-- A countable family of sets with finite antidiagonals does not contain every finite set. -/
lemma exists_finite_not_subset (𝒱 : Set (Set DeletedRadius))
    (hfin : ∀ V ∈ 𝒱, (antiDiag V).Finite) (hc : 𝒱.Countable) :
    ∃ F : Set DeletedRadius, F.Finite ∧ ∀ V ∈ 𝒱, ¬ F ⊆ V := by
  by_contra h
  push Not at h
  have : (univ : Set ℝ) ⊆ ⋃ V ∈ 𝒱, antiDiag V := by
    intro x _
    obtain ⟨V, hV, hsub⟩ := h {toT (x, 0), toT (-x, 0)} (by simp)
    exact mem_iUnion₂.2 ⟨V, hV, hsub (by simp), hsub (by simp)⟩
  exact Cardinal.not_countable_real
    ((hc.biUnion fun V hV ↦ (hfin V hV).countable).mono this)

end PiBase.DeletedRadius
