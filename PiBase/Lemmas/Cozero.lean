module

public import Mathlib
public import PiBase.Properties.BasicallyDisconnectedSpace

/-!
# Cozero sets and convergent sequences in basically disconnected spaces
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A countable union of cozero sets is a cozero set. -/
theorem exists_cozero_iUnion {X : Type*} [TopologicalSpace X] (G : ℕ → C(X, ℝ))
    (hG : ∀ n y, 0 ≤ G n y ∧ G n y ≤ 1) :
    ∃ h : C(X, ℝ), {y | 0 < h y} = ⋃ n, {y | 0 < G n y} := by
  have hs : Summable fun n : ℕ => ((1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : ∀ y, Summable fun n : ℕ => (1 / 2 : ℝ) ^ n * G n y := fun y =>
    Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hG n y).1)
      (fun n => mul_le_of_le_one_right (by positivity) (hG n y).2) hs
  refine ⟨⟨fun y => ∑' n, (1 / 2 : ℝ) ^ n * G n y, ?_⟩, ?_⟩
  · refine continuous_tsum (u := fun n : ℕ => (1 / 2 : ℝ) ^ n)
      (fun n => continuous_const.mul (G n).continuous) hs fun n y => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hG n y).1)]
    exact mul_le_of_le_one_right (by positivity) (hG n y).2
  · ext y
    simp only [mem_setOf_eq, ContinuousMap.coe_mk, mem_iUnion]
    constructor
    · intro h
      by_contra hn
      push Not at hn
      have : ∀ n, (1 / 2 : ℝ) ^ n * G n y = 0 := fun n =>
        by rw [le_antisymm (hn n) (hG n y).1, mul_zero]
      rw [tsum_congr this, tsum_zero] at h
      exact lt_irrefl _ h
    · rintro ⟨n, hn⟩
      exact (hsum y).tsum_pos (fun n => mul_nonneg (by positivity) (hG n y).1) n
        (mul_pos (by positivity) hn)

section Step

variable {X : Type*} [TopologicalSpace X] [T35Space X]

/-- One step of the construction: given a closed set `B` not containing `x` and a sequence
`a n → x` with `a n ≠ x`, find a late index `k` and a function `f : X → [0, 1]` with
`f (a k) = 1` vanishing on `B ∪ {x}`. -/
theorem exists_step {x : X} {B : Set X} (hB : IsClosed B) (hxB : x ∉ B) {a : ℕ → X}
    (ha : Tendsto a atTop (𝓝 x)) (hne : ∀ n, a n ≠ x) (m : ℕ) :
    ∃ k, m ≤ k ∧ ∃ f : C(X, ℝ), (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧ f (a k) = 1 ∧
      (∀ y ∈ B, f y = 0) ∧ f x = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.eventually (hB.isOpen_compl.mem_nhds hxB))
  refine ⟨max m N, le_max_left _ _, ?_⟩
  have hk : a (max m N) ∉ B ∪ {x} := by
    rintro (h | h)
    · exact hN _ (le_max_right _ _) h
    · exact hne _ h
  obtain ⟨f, hf, hf0, hf1⟩ := CompletelyRegularSpace.completely_regular (a (max m N)) (B ∪ {x})
    (hB.union isClosed_singleton) hk
  refine ⟨⟨fun y => 1 - (f y : ℝ), by fun_prop⟩, fun y => ⟨?_, ?_⟩, ?_, fun y hy => ?_, ?_⟩
  · simp only [ContinuousMap.coe_mk, sub_nonneg]; exact (f y).2.2
  · simp only [ContinuousMap.coe_mk]; linarith [(f y).2.1]
  · simp [hf0]
  · simp [hf1 (Or.inl hy)]
  · simp [hf1 (Or.inr rfl)]

/-- In a basically disconnected completely regular `T₁` space, a sequence converging to `x`
cannot avoid `x`. -/
theorem BasicallyDisconnectedSpace.false_of_tendsto_of_ne [BasicallyDisconnectedSpace X]
    {x : X} {a : ℕ → X} (ha : Tendsto a atTop (𝓝 x)) (hne : ∀ n, a n ≠ x) : False := by
  classical
  let S := {p : Set X × ℕ // IsClosed p.1 ∧ x ∉ p.1}
  have step : ∀ s : S, ∃ (k : ℕ) (f : C(X, ℝ)), s.1.2 ≤ k ∧ (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧
      f (a k) = 1 ∧ (∀ y ∈ s.1.1, f y = 0) ∧ f x = 0 := fun s => by
    obtain ⟨k, hk, f, h⟩ := exists_step s.2.1 s.2.2 ha hne s.1.2
    exact ⟨k, f, hk, h⟩
  choose K F hKc hF01 hFa hFB hFx using step
  let nxt : S → S := fun s => ⟨(s.1.1 ∪ {y | 1 / 2 ≤ F s y}, K s + 1),
    ⟨s.2.1.union (isClosed_le continuous_const (F s).continuous), by
      simp only [mem_union, mem_setOf_eq, hFx, not_or, not_le]
      exact ⟨s.2.2, by norm_num⟩⟩⟩
  let s0 : S := ⟨(∅, 0), isClosed_empty, notMem_empty x⟩
  let sq : ℕ → S := fun n => nxt^[n] s0
  have hsq : ∀ n, sq (n + 1) = nxt (sq n) := fun n => Function.iterate_succ_apply' _ _ _
  let k : ℕ → ℕ := fun n => K (sq n)
  let f : ℕ → C(X, ℝ) := fun n => F (sq n)
  have hB : ∀ n, (sq (n + 1)).1.1 = (sq n).1.1 ∪ {y | 1 / 2 ≤ f n y} := fun n => by
    rw [hsq]
  have hc : ∀ n, (sq (n + 1)).1.2 = k n + 1 := fun n => by rw [hsq]
  have hk_mono : ∀ n, k n + 1 ≤ k (n + 1) := fun n => by
    have := hKc (sq (n + 1))
    rw [hc] at this
    exact this
  have hk_ge : ∀ n, n ≤ k n := fun n => by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact (Nat.succ_le_succ ih).trans (hk_mono n)
  have hsub : ∀ i j, i < j → {y | 1 / 2 ≤ f i y} ⊆ (sq j).1.1 := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => rw [hB]; exact subset_union_right
    | succ j hj ih => rw [hB]; exact ih.trans subset_union_left
  have hdisj : ∀ i j, i < j → ∀ y, 1 / 2 < f i y → ¬ (1 / 2 < f j y) := by
    intro i j hij y hy hy'
    have h0 : f j y = 0 := hFB (sq j) y (hsub i j hij hy.le)
    linarith
  let g : ℕ → C(X, ℝ) := fun n => ⟨fun y => max (f n y - 1 / 2) 0, by fun_prop⟩
  have hg01 : ∀ n y, 0 ≤ g n y ∧ g n y ≤ 1 := fun n y => by
    have := hF01 (sq n) y
    refine ⟨le_max_right _ _, max_le ?_ zero_le_one⟩
    show f n y - 1 / 2 ≤ 1
    linarith [this.2]
  have hgpos : ∀ n y, 0 < g n y ↔ 1 / 2 < f n y := fun n y => by
    show 0 < max (f n y - 1 / 2) 0 ↔ _
    rw [lt_max_iff]
    simp
  obtain ⟨hE, hEs⟩ := exists_cozero_iUnion (fun j => g (2 * j)) fun j y => hg01 _ y
  obtain ⟨hO, hOs⟩ := exists_cozero_iUnion (fun j => g (2 * j + 1)) fun j y => hg01 _ y
  have hdU : ∀ y, y ∈ {y | 0 < hE y} → y ∉ {y | 0 < hO y} := by
    intro y hy hy'
    rw [hEs] at hy
    rw [hOs] at hy'
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy'
    rw [mem_setOf_eq, hgpos] at hi hj
    rcases lt_or_gt_of_ne (show 2 * i ≠ 2 * j + 1 by omega) with h | h
    · exact hdisj _ _ h y hi hj
    · exact hdisj _ _ h y hj hi
  have hVo : IsOpen {y | 0 < hO y} := isOpen_lt continuous_const hO.continuous
  have hcl := BasicallyDisconnectedSpace.isOpen_closure hE
  have htend : ∀ r : ℕ, Tendsto (fun j => a (k (2 * j + r))) atTop (𝓝 x) := fun r =>
    ha.comp (tendsto_atTop_mono
      (fun j => by have := hk_ge (2 * j + r); simp only [id]; omega) tendsto_id)
  have hxU : x ∈ closure {y | 0 < hE y} := by
    refine mem_closure_of_tendsto (htend 0) (Eventually.of_forall fun j => ?_)
    rw [hEs]
    refine mem_iUnion.2 ⟨j, ?_⟩
    show 0 < g (2 * j) _
    rw [hgpos]
    have := hFa (sq (2 * j))
    change (1 : ℝ) / 2 < F (sq (2 * j)) (a (K (sq (2 * j))))
    rw [this]
    norm_num
  have hxV : x ∈ closure {y | 0 < hO y} := by
    refine mem_closure_of_tendsto (htend 1) (Eventually.of_forall fun j => ?_)
    rw [hOs]
    refine mem_iUnion.2 ⟨j, ?_⟩
    show 0 < g (2 * j + 1) _
    rw [hgpos]
    have := hFa (sq (2 * j + 1))
    change (1 : ℝ) / 2 < F (sq (2 * j + 1)) (a (K (sq (2 * j + 1))))
    rw [this]
    norm_num
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hxV _ hcl hxU
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hz1 _ hVo hz2
  exact hdU w hw2 hw1

end Step

end PiBase
