module

public import Mathlib
public import PiBase.Properties.AlmostDiscreteSpace

/-!
# T000643: $T_1$ ∧ First countable ∧ Almost discrete ⇒ Completely metrizable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- If all points except `p` are isolated and `r` is a positive function away from `p`
whose sublevel sets form a neighborhood base of `p`, then `X` is completely metrizable. -/
private theorem completelyMetrizable_of_radius {X : Type*} [TopologicalSpace X] (p : X)
    (r : X → ℝ) (hr0 : ∀ x, 0 ≤ r x) (hrp : ∀ x, r x = 0 ↔ x = p)
    (hiso : ∀ x ≠ p, IsOpen ({x} : Set X))
    (h2 : ∀ ε > 0, {x | r x < ε} ∈ 𝓝 p) (h3 : ∀ s ∈ 𝓝 p, ∃ ε > 0, {x | r x < ε} ⊆ s) :
    TopologicalSpace.IsCompletelyMetrizableSpace X := by
  classical
  let d : X → X → ℝ := fun x y ↦ if x = y then 0 else max (r x) (r y)
  have hd_pos : ∀ x y, x ≠ y → r x ≤ d x y ∧ r y ≤ d x y := fun x y h ↦ by
    simp [d, h]
  have hd_nn : ∀ x y, 0 ≤ d x y := fun x y ↦ by
    unfold d; split_ifs
    · exact le_rfl
    · exact (hr0 x).trans (le_max_left _ _)
  have hdz : ∀ x y, d x y = 0 → x = y := fun x y h ↦ by
    by_contra hne
    have h1 := (hd_pos x y hne).1
    have h2 := (hd_pos x y hne).2
    rw [h] at h1 h2
    have hx : x = p := (hrp x).1 (le_antisymm h1 (hr0 x))
    have hy : y = p := (hrp y).1 (le_antisymm h2 (hr0 y))
    exact hne (hx.trans hy.symm)
  have hH : ∀ s : Set X, IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, d x y < ε → y ∈ s := by
    intro s
    constructor
    · intro hs x hx
      by_cases hxp : x = p
      · subst hxp
        obtain ⟨ε, hε, hεs⟩ := h3 s (hs.mem_nhds hx)
        refine ⟨ε, hε, fun y hy ↦ hεs ?_⟩
        by_cases hyx : x = y
        · rw [← hyx]; show r x < ε; rw [(hrp x).2 rfl]; exact hε
        · have := (hd_pos x y hyx).2
          exact lt_of_le_of_lt this hy
      · have hpos : 0 < r x := lt_of_le_of_ne (hr0 x) fun h ↦ hxp ((hrp x).1 h.symm)
        refine ⟨r x, hpos, fun y hy ↦ ?_⟩
        by_cases hyx : x = y
        · rw [← hyx]; exact hx
        · exact absurd ((hd_pos x y hyx).1.trans_lt hy) (lt_irrefl _)
    · intro h
      rw [isOpen_iff_mem_nhds]
      intro x hx
      by_cases hxp : x = p
      · subst hxp
        obtain ⟨ε, hε, hεs⟩ := h x hx
        refine mem_of_superset (h2 ε hε) fun y hy ↦ hεs y ?_
        by_cases hyx : x = y
        · simp [d, hyx, hε]
        · have : d x y = max (r x) (r y) := by simp [d, hyx]
          rw [this, (hrp x).2 rfl]
          exact max_lt hε hy
      · exact mem_of_superset ((hiso x hxp).mem_nhds rfl) (singleton_subset_iff.2 hx)
  let m : MetricSpace X := MetricSpace.ofDistTopology d (fun x ↦ by simp [d])
    (fun x y ↦ by
      by_cases h : x = y
      · simp [d, h]
      · simp [d, h, Ne.symm h, max_comm])
    (fun x y z ↦ by
      by_cases hxz : x = z
      · simpa [d, hxz] using add_nonneg (hd_nn x y) (hd_nn y z) |>.trans_eq' (by simp [d, hxz])
      · by_cases hxy : x = y
        · subst hxy; simp [d]
        · by_cases hyz : y = z
          · subst hyz; simp [d]
          · have e1 : d x z = max (r x) (r z) := by simp [d, hxz]
            have e2 : d x y = max (r x) (r y) := by simp [d, hxy]
            have e3 : d y z = max (r y) (r z) := by simp [d, hyz]
            rw [e1, e2, e3]
            have := hr0 y
            have := hr0 x
            have := hr0 z
            refine max_le ?_ ?_
            · exact (le_max_left _ _).trans (le_add_of_nonneg_right (le_max_of_le_left ‹_›))
            · exact (le_max_right _ _).trans (le_add_of_nonneg_left (le_max_of_le_left ‹_›)))
    hH hdz
  refine ⟨⟨m, rfl, ?_⟩⟩
  let _ := m
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rw [Metric.cauchySeq_iff] at hu
  by_cases hc : ∃ ε > 0, ∀ N, ∃ n ≥ N, ε ≤ r (u n)
  · obtain ⟨ε, hε, hεN⟩ := hc
    obtain ⟨N, hN⟩ := hu ε hε
    obtain ⟨n, hn, hεn⟩ := hεN N
    refine ⟨u n, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop N] with k hk
    by_contra hne
    have hne' : u n ≠ u k := hne
    have := hN k hk n hn
    have h3 : dist (u k) (u n) = d (u k) (u n) := rfl
    have := (hd_pos (u k) (u n) (Ne.symm hne')).2
    linarith [‹dist (u k) (u n) < ε›]
  · push Not at hc
    refine ⟨p, fun s hs ↦ ?_⟩
    obtain ⟨ε, hε, hεs⟩ := h3 s hs
    obtain ⟨N, hN⟩ := hc ε hε
    exact mem_atTop_sets.2 ⟨N, fun n hn ↦ hεs (hN n hn)⟩

/-- $T_1$ ∧ First countable ∧ Almost discrete ⇒ Completely metrizable -/
@[pibase topology T000643]
theorem isCompletelyMetrizableSpace_of_t1Space_of_firstCountableTopology_of_almostDiscreteSpace
    (X : Type*) [TopologicalSpace X] [T1Space X] [FirstCountableTopology X]
    [AlmostDiscreteSpace X] :
    TopologicalSpace.IsCompletelyMetrizableSpace X := by
  classical
  obtain ⟨p, -, hiso⟩ := AlmostDiscreteSpace.exists_point (X := X)
  obtain ⟨U, hU⟩ := (𝓝 p).exists_antitone_basis
  have hex : ∀ x : X, x ≠ p → ∃ n, x ∉ U n := fun x hx ↦ by
    obtain ⟨n, -, hn⟩ := hU.toHasBasis.mem_iff.1 (isOpen_compl_singleton.mem_nhds
      (show p ∈ ({x}ᶜ : Set X) from fun h ↦ hx (mem_singleton_iff.1 h).symm))
    exact ⟨n, fun h ↦ hn h rfl⟩
  let r : X → ℝ := fun x ↦ if h : x = p then 0 else (1 / 2) ^ (Nat.find (hex x h))
  have hpos : ∀ x (h : x ≠ p), r x = (1 / 2) ^ (Nat.find (hex x h)) := fun x h ↦ by simp [r, h]
  have hrp : ∀ x, r x = 0 ↔ x = p := fun x ↦ by
    by_cases h : x = p
    · simp [r, h]
    · simp [hpos x h, h]
  have hlt : ∀ x k, r x < (1 / 2) ^ k ↔ x ∈ U k := fun x k ↦ by
    by_cases h : x = p
    · subst h
      simp [r, mem_of_mem_nhds (hU.mem k)]
    · rw [hpos x h]
      have hmono : ∀ a b : ℕ, ((1 / 2 : ℝ) ^ a < (1 / 2) ^ b ↔ b < a) := fun a b ↦
        pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)
      rw [hmono]
      constructor
      · intro hk
        have := Nat.find_min (hex x h) hk
        simpa using this
      · intro hx
        by_contra hk
        push Not at hk
        have h1 : x ∉ U (Nat.find (hex x h)) := Nat.find_spec (hex x h)
        exact h1 (hU.antitone hk hx)
  refine completelyMetrizable_of_radius p r (fun x ↦ ?_) hrp hiso (fun ε hε ↦ ?_) (fun s hs ↦ ?_)
  · by_cases h : x = p
    · simp [r, h]
    · rw [hpos x h]; positivity
  · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine mem_of_superset (hU.mem k) fun x hx ↦ ?_
    exact ((hlt x k).2 hx).trans hk
  · obtain ⟨k, -, hk⟩ := hU.toHasBasis.mem_iff.1 hs
    exact ⟨(1 / 2) ^ k, by positivity, fun x hx ↦ hk ((hlt x k).1 hx)⟩

end PiBase
