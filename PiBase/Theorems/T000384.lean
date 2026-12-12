module

public import Mathlib
public import PiBase.Properties.RealcompactSpace

/-!
# T000384: $T_3$ ∧ Lindelöf ⇒ Realcompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_3$ ∧ Lindelöf ⇒ Realcompact -/
@[pibase topology T000384]
theorem realcompactSpace_of_t3Space_of_lindelofSpace (X : Type*) [TopologicalSpace X] [T3Space X]
    [LindelofSpace X] :
    RealcompactSpace X := by
  -- `X` is normal, hence completely regular
  have : NormalSpace X := inferInstance
  let e : X → C(X, ℝ) → ℝ := fun x f ↦ f x
  have hcont : Continuous e := continuous_pi fun f ↦ f.continuous
  have hind : IsInducing e := by
    refine isInducing_iff_nhds.2 fun x ↦ le_antisymm (hcont.tendsto x).le_comap ?_
    intro U hU
    refine mem_comap.2 ?_
    obtain ⟨f, hfc, hfx, hf1⟩ := CompletelyRegularSpace.completely_regular_isOpen x
      (interior U) isOpen_interior (mem_interior_iff_mem_nhds.2 hU)
    let g : C(X, ℝ) := ⟨fun y ↦ (f y : ℝ), continuous_subtypeVal.comp hfc⟩
    refine ⟨{q | q g < 1}, (isOpen_lt (continuous_apply g) continuous_const).mem_nhds ?_, ?_⟩
    · simp [e, g, hfx]
    · intro y hy
      by_contra hyU
      have := hf1 (fun h ↦ hyU (interior_subset h))
      simp only [mem_preimage, mem_ofPred_eq, e, g, ContinuousMap.coe_mk] at hy
      rw [this] at hy
      simp at hy
  refine ⟨_, e, ⟨hind, hind.injective⟩, ?_⟩
  rw [← closure_subset_iff_isClosed]
  intro p hp
  by_contra hpn
  have hx : ∀ x, ∃ f : C(X, ℝ), f x ≠ p f := by
    intro x
    by_contra! h
    exact hpn ⟨x, funext h⟩
  choose f hf using hx
  obtain ⟨r, hr, hcov⟩ := LindelofSpace.elim_nhds_subcover (fun x ↦ {y | f x y ≠ p (f x)})
    fun x ↦ (isOpen_ne_fun (f x).continuous continuous_const).mem_nhds (hf x)
  rcases r.eq_empty_or_nonempty with rfl | hrne
  · obtain ⟨_, -, x, rfl⟩ := mem_closure_iff.1 hp univ isOpen_univ trivial
    simpa using hcov.ge (mem_univ x)
  obtain ⟨a, rfl⟩ := hr.exists_eq_range hrne
  let g : ℕ → C(X, ℝ) := fun n ↦ f (a n)
  let c : ℕ → ℝ := fun n ↦ p (g n)
  let φ : ℕ → X → ℝ := fun n y ↦ (1 / 2 : ℝ) ^ n * min 1 |g n y - c n|
  have hφ0 : ∀ n y, 0 ≤ φ n y := fun n y ↦ by positivity
  have hφle : ∀ n y, φ n y ≤ (1 / 2 : ℝ) ^ n := fun n y ↦
    mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  have hφs : ∀ y, Summable (φ · y) := fun y ↦
    summable_geometric_two.of_nonneg_of_le (hφ0 · y) (hφle · y)
  let h : X → ℝ := fun y ↦ ∑' n, φ n y
  have hhc : Continuous h := continuous_tsum (fun n ↦ continuous_const.mul
      (continuous_const.min (((g n).continuous.sub continuous_const).abs)))
    summable_geometric_two fun n y ↦ by
      rw [Real.norm_of_nonneg (hφ0 n y)]
      exact hφle n y
  have hpos : ∀ y, 0 < h y := by
    intro y
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := mem_iUnion₂.1 (hcov.ge (mem_univ y))
    refine (hφs y).tsum_pos (hφ0 · y) n ?_
    have : 0 < |g n y - c n| := abs_pos.2 (sub_ne_zero.2 hn)
    positivity
  have hbound : ∀ y N, h y ≤ ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n * |g n y - c n| +
      2 * (1 / 2 : ℝ) ^ N := by
    intro y N
    rw [show h y = _ from ((hφs y).sum_add_tsum_nat_add N).symm]
    gcongr with n
    · exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    · calc ∑' n, φ (n + N) y ≤ ∑' n, (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ n := by
            refine Summable.tsum_le_tsum (fun n ↦ (hφle _ y).trans_eq (by ring))
              ((summable_nat_add_iff N).2 (hφs y)) (summable_geometric_two.mul_left _)
        _ = 2 * (1 / 2 : ℝ) ^ N := by rw [tsum_mul_left, tsum_geometric_two, mul_comm]
  let k : C(X, ℝ) := ⟨fun y ↦ (h y)⁻¹, hhc.inv₀ fun y ↦ (hpos y).ne'⟩
  set M := |p k| + 1 with hM
  have hM0 : 0 < M := by positivity
  set δ := 1 / (4 * M) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hδ0) (by norm_num : (1 / 2 : ℝ) < 1)
  let W : Set (C(X, ℝ) → ℝ) := {q | |q k - p k| < δ / 2} ∩
    ⋂ n ∈ Finset.range N, {q | |q (g n) - c n| < δ / 2}
  have hWo : IsOpen W := by
    refine (isOpen_lt ((continuous_apply k).sub continuous_const).abs continuous_const).inter
      (isOpen_biInter_finset fun n _ ↦ ?_)
    exact isOpen_lt ((continuous_apply _).sub continuous_const).abs continuous_const
  have hpW : p ∈ W := by
    refine ⟨by simpa using half_pos hδ0, mem_iInter₂.2 fun n _ ↦ ?_⟩
    simpa [c] using half_pos hδ0
  obtain ⟨_, ⟨hWk, hWg⟩, x, rfl⟩ := mem_closure_iff.1 hp W hWo hpW
  have hsum : ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n * |g n x - c n| ≤ 2 * (δ / 2) := by
    calc ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n * |g n x - c n|
        ≤ ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n * (δ / 2) := by
          gcongr with n hn
          exact (mem_iInter₂.1 hWg n hn).le
      _ = (∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n) * (δ / 2) := by rw [Finset.sum_mul]
      _ ≤ 2 * (δ / 2) := by gcongr; exact sum_geometric_two_le N
  have hhx : h x < 2 * δ := by linarith [hbound x N]
  have hkx : k x * h x = 1 := inv_mul_cancel₀ (hpos x).ne'
  have hk : k x < M := by
    have : |k x - p k| < δ / 2 := hWk
    have hδ1 : δ ≤ 1 / 4 := by
      rw [hδ]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [abs_nonneg (p k)])
    linarith [abs_lt.1 this, le_abs_self (p k)]
  have h2 : 2 * δ * (2 * M) = 1 := by rw [hδ]; field_simp; ring
  nlinarith [hpos x, (hpos x).le]

end PiBase
