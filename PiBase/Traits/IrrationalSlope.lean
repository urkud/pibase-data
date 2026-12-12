module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.HasCutPoint
public import PiBase.Properties.CountablyManySelfMaps
public import PiBase.Properties.SemimetrizableSpace
public import PiBase.Properties.FixedPointProperty
public import PiBase.Properties.HomogeneousSpace
public import PiBase.Properties.LocallyMetrizableSpace
public import PiBase.Properties.BiconnectedSpace
public import PiBase.Properties.SemiregularSpace
public import PiBase.Spaces.IrrationalSlope

/-!
# Traits of `IrrationalSlope` (S000067)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.IrrationalSlope


/-- The point of `ℚ × ℚ` underlying a point. -/
abbrev pt (x : IrrationalSlope) : ℚ × ℚ := (WithTopology.ofTopology x).1

/-- The point of the space with given coordinates. -/
abbrev mk (p : ℚ × ℚ) (h : 0 ≤ p.2) : IrrationalSlope := WithTopology.toTopology _ ⟨p, h⟩

theorem pt_injective : Function.Injective (pt : IrrationalSlope → ℚ × ℚ) := fun x y h =>
  WithTopology.ofTopology_injective _ (Subtype.ext h)

theorem nonneg (x : IrrationalSlope) : 0 ≤ (pt x).2 := (WithTopology.ofTopology x).2

/-- Left foot of the lines through `p` with slope `±√3`. -/
noncomputable def aL (p : ℚ × ℚ) : ℝ := (p.1 : ℝ) - (p.2 : ℝ) / Real.sqrt 3

/-- Right foot of the lines through `p` with slope `±√3`. -/
noncomputable def aR (p : ℚ × ℚ) : ℝ := (p.1 : ℝ) + (p.2 : ℝ) / Real.sqrt 3

/-- The basic neighbourhood `N_ε(p)`, as a set of pairs. -/
def N (p : ℚ × ℚ) (ε : ℝ) : Set (ℚ × ℚ) :=
  {q | q = p ∨ (q.2 = 0 ∧ (|(q.1 : ℝ) - aL p| < ε ∨ |(q.1 : ℝ) - aR p| < ε))}

theorem aL_axis {p : ℚ × ℚ} (h : p.2 = 0) : aL p = p.1 := by simp [aL, h]

theorem aR_axis {p : ℚ × ℚ} (h : p.2 = 0) : aR p = p.1 := by simp [aR, h]

theorem N_mono {p : ℚ × ℚ} {ε ε' : ℝ} (h : ε ≤ ε') : N p ε ⊆ N p ε' := by
  rintro q (hq | ⟨h0, h1 | h1⟩)
  · exact Or.inl hq
  · exact Or.inr ⟨h0, Or.inl (h1.trans_le h)⟩
  · exact Or.inr ⟨h0, Or.inr (h1.trans_le h)⟩

theorem isOpen_N(p : ℚ × ℚ) (h : 0 ≤ p.2) {ε : ℝ} (hε : 0 < ε) :
    IsOpen (pt ⁻¹' N p ε : Set IrrationalSlope) :=
  (WithTopology.isOpen_iff _).2 (isOpen_generateFrom_of_mem ⟨p.1, p.2, ε, h, hε, rfl⟩)

theorem exists_N {s : Set IrrationalSlope.Carrier}
    (h : GenerateOpen {S | ∃ (px py : ℚ) (ε : ℝ), 0 ≤ py ∧ 0 < ε ∧
      S = {q : IrrationalSlope.Carrier | q.val = (px, py) ∨
        (q.val.2 = 0 ∧
          (|(q.val.1 : ℝ) - ((px : ℝ) - (py : ℝ) / Real.sqrt 3)| < ε ∨
           |(q.val.1 : ℝ) - ((px : ℝ) + (py : ℝ) / Real.sqrt 3)| < ε))}} s)
    {p : IrrationalSlope.Carrier} (hp : p ∈ s) :
    ∃ ε > 0, ∀ q : IrrationalSlope.Carrier, q.1 ∈ N p.1 ε → q ∈ s := by
  induction h generalizing p with
  | basic s hs =>
    obtain ⟨px, py, ε, hpy, hε, rfl⟩ := hs
    rcases hp with hp | ⟨hp0, hp1⟩
    · refine ⟨ε, hε, fun q hq => ?_⟩
      rcases hq with hq | ⟨hq0, hq1⟩
      · left; rw [hq, hp]
      · right
        refine ⟨hq0, ?_⟩
        rw [hp] at hq1
        exact hq1
    · -- the center lies on the axis
      have step : ∀ c : ℝ, |(p.1.1 : ℝ) - c| < ε → ∃ δ > 0, ∀ q : IrrationalSlope.Carrier,
          q.1 ∈ N p.1 δ → q = p ∨ (q.1.2 = 0 ∧ |(q.1.1 : ℝ) - c| < ε) := by
        intro c hc
        refine ⟨ε - |(p.1.1 : ℝ) - c|, by linarith, fun q hq => ?_⟩
        rcases hq with hq | ⟨hq0, hq1⟩
        · exact Or.inl (Subtype.ext hq)
        · right
          refine ⟨hq0, ?_⟩
          rw [aL_axis hp0, aR_axis hp0] at hq1
          have : |(q.1.1 : ℝ) - p.1.1| < ε - |(p.1.1 : ℝ) - c| := by
            rcases hq1 with h | h <;> exact h
          calc |(q.1.1 : ℝ) - c| = |((q.1.1 : ℝ) - p.1.1) + ((p.1.1 : ℝ) - c)| := by ring_nf
            _ ≤ |(q.1.1 : ℝ) - p.1.1| + |(p.1.1 : ℝ) - c| := abs_add_le _ _
            _ < ε := by linarith
      rcases hp1 with h | h
      · obtain ⟨δ, hδ, H⟩ := step _ h
        refine ⟨δ, hδ, fun q hq => ?_⟩
        rcases H q hq with rfl | ⟨h0, h1⟩
        · exact Or.inr ⟨hp0, Or.inl h⟩
        · exact Or.inr ⟨h0, Or.inl h1⟩
      · obtain ⟨δ, hδ, H⟩ := step _ h
        refine ⟨δ, hδ, fun q hq => ?_⟩
        rcases H q hq with rfl | ⟨h0, h1⟩
        · exact Or.inr ⟨hp0, Or.inr h⟩
        · exact Or.inr ⟨h0, Or.inr h1⟩
  | univ => exact ⟨1, one_pos, fun _ _ => trivial⟩
  | inter s t _ _ ihs iht =>
    obtain ⟨ε₁, h₁, H₁⟩ := ihs hp.1
    obtain ⟨ε₂, h₂, H₂⟩ := iht hp.2
    refine ⟨min ε₁ ε₂, lt_min h₁ h₂, fun q hq => ⟨H₁ q (N_mono (min_le_left _ _) hq),
      H₂ q (N_mono (min_le_right _ _) hq)⟩⟩
  | sUnion S _ ih =>
    obtain ⟨t, ht, hpt⟩ := hp
    obtain ⟨ε, hε, H⟩ := ih t ht hpt
    exact ⟨ε, hε, fun q hq => ⟨t, ht, H q hq⟩⟩


theorem hasBasis_nhds (x : IrrationalSlope) :
    (𝓝 x).HasBasis (fun ε : ℝ => 0 < ε) (fun ε => (pt ⁻¹' N (pt x) ε : Set IrrationalSlope)) := by
  rw [Filter.hasBasis_iff]
  intro s
  rw [mem_nhds_iff]
  constructor
  · rintro ⟨U, hUs, hU, hxU⟩
    obtain ⟨ε, hε, H⟩ := exists_N (s := WithTopology.toTopology _ ⁻¹' U) hU
      (p := WithTopology.ofTopology x) hxU
    exact ⟨ε, hε, fun y hy => hUs (H (WithTopology.ofTopology y) hy)⟩
  · rintro ⟨ε, hε, hsub⟩
    exact ⟨_, hsub, isOpen_N _ (nonneg x) hε, Or.inl rfl⟩

/-- S000067 has P000057. -/
@[pibase_trait]
theorem countable : Countable IrrationalSlope := pt_injective.countable

theorem mem_N_self (p : ℚ × ℚ) (ε : ℝ) : p ∈ N p ε := Or.inl rfl


theorem sqrt3_irrational : Irrational (Real.sqrt 3) := by
  have := Nat.prime_three.irrational_sqrt
  simpa using this

/-- Feet of the lines through two distinct points with slopes `±√3` are all distinct. -/
theorem foot_ne {p q : ℚ × ℚ} (hp : 0 ≤ p.2) (hq : 0 ≤ q.2) (hpq : p ≠ q) {σ τ : ℚ}
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    (p.1 : ℝ) + σ * (p.2 / Real.sqrt 3) ≠ q.1 + τ * (q.2 / Real.sqrt 3) := by
  intro h
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have h1 : ((p.1 - q.1 : ℚ) : ℝ) * Real.sqrt 3 = ((τ * q.2 - σ * p.2 : ℚ) : ℝ) := by
    push_cast
    field_simp at h
    linarith
  by_cases hx : p.1 - q.1 = 0
  · rw [hx] at h1
    simp only [Rat.cast_zero, zero_mul] at h1
    have h2 : τ * q.2 - σ * p.2 = 0 := by exact_mod_cast h1.symm
    have hx' : p.1 = q.1 := by linarith
    apply hpq
    refine Prod.ext hx' ?_
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> simp at h2 <;> linarith
  · apply sqrt3_irrational
    refine ⟨(τ * q.2 - σ * p.2) / (p.1 - q.1), ?_⟩
    have hd : (p.1 : ℝ) - q.1 ≠ 0 := by exact_mod_cast hx
    push_cast at h1 ⊢
    rw [div_eq_iff hd]
    linarith


theorem foot_ne' {p q : ℚ × ℚ} (hp : 0 ≤ p.2) (hq : 0 ≤ q.2) (hpq : p ≠ q) {A B : ℝ}
    (hA : A = aL p ∨ A = aR p) (hB : B = aL q ∨ B = aR q) : A ≠ B := by
  have e1 : aL p = (p.1 : ℝ) + ((-1 : ℚ) : ℝ) * (p.2 / Real.sqrt 3) := by simp [aL]; ring
  have e2 : aR p = (p.1 : ℝ) + ((1 : ℚ) : ℝ) * (p.2 / Real.sqrt 3) := by simp [aR]
  have e3 : aL q = (q.1 : ℝ) + ((-1 : ℚ) : ℝ) * (q.2 / Real.sqrt 3) := by simp [aL]; ring
  have e4 : aR q = (q.1 : ℝ) + ((1 : ℚ) : ℝ) * (q.2 / Real.sqrt 3) := by simp [aR]
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  · rw [e1, e3]; exact foot_ne hp hq hpq (Or.inr rfl) (Or.inr rfl)
  · rw [e1, e4]; exact foot_ne hp hq hpq (Or.inr rfl) (Or.inl rfl)
  · rw [e2, e3]; exact foot_ne hp hq hpq (Or.inl rfl) (Or.inr rfl)
  · rw [e2, e4]; exact foot_ne hp hq hpq (Or.inl rfl) (Or.inl rfl)

theorem exists_disjoint_N {p q : ℚ × ℚ} (hp : 0 ≤ p.2) (hq : 0 ≤ q.2) (hpq : p ≠ q) :
    ∃ ε > 0, Disjoint (N p ε) (N q ε) := by
  have pos : ∀ A B : ℝ, (A = aL p ∨ A = aR p) → (B = aL q ∨ B = aR q) → 0 < |A - B| :=
    fun A B hA hB => abs_pos.2 (sub_ne_zero.2 (foot_ne' hp hq hpq hA hB))
  set m := min (min |aL p - aL q| |aL p - aR q|) (min |aR p - aL q| |aR p - aR q|) with hm
  have hm0 : 0 < m := lt_min (lt_min (pos _ _ (Or.inl rfl) (Or.inl rfl)) (pos _ _ (Or.inl rfl)
    (Or.inr rfl))) (lt_min (pos _ _ (Or.inr rfl) (Or.inl rfl)) (pos _ _ (Or.inr rfl) (Or.inr rfl)))
  have hgap : ∀ A B : ℝ, (A = aL p ∨ A = aR p) → (B = aL q ∨ B = aR q) → m ≤ |A - B| := by
    rintro A B (rfl | rfl) (rfl | rfl)
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have key : ∀ (x A B : ℝ), |x - A| < m / 2 → |x - B| < m / 2 → |A - B| < m := by
    intro x A B h1 h2
    calc |A - B| = |(x - B) - (x - A)| := by ring_nf
      _ ≤ |x - B| + |x - A| := abs_sub _ _
      _ < m := by linarith
  refine ⟨m / 2, by positivity, Set.disjoint_left.2 fun z hzp hzq => ?_⟩
  have hLq : ∀ B, (B = aL q ∨ B = aR q) → ∀ y : ℝ, y = aL p ∨ y = aR p → ¬ |y - B| < m / 2 :=
    fun B hB y hy h => by linarith [hgap y B hy hB]
  rcases hzp with rfl | ⟨hz0, hzp⟩
  · rcases hzq with h | ⟨hz0, hzq⟩
    · exact hpq h
    · have e : (z.1 : ℝ) = aL z := (aL_axis hz0).symm
      rcases hzq with h | h
      · exact hLq _ (Or.inl rfl) _ (Or.inl e) h
      · exact hLq _ (Or.inr rfl) _ (Or.inl e) h
  · rcases hzq with rfl | ⟨-, hzq⟩
    · have e : (z.1 : ℝ) = aL z := (aL_axis hz0).symm
      rcases hzp with h | h
      · have := hgap _ _ (Or.inl rfl) (Or.inl e) 
        rw [abs_sub_comm] at this
        linarith
      · have := hgap _ _ (Or.inr rfl) (Or.inl e)
        rw [abs_sub_comm] at this
        linarith
    · rcases hzp with h | h <;> rcases hzq with h' | h'
      · have := key _ _ _ h h'; linarith [hgap _ _ (Or.inl rfl) (Or.inl rfl)]
      · have := key _ _ _ h h'; linarith [hgap _ _ (Or.inl rfl) (Or.inr rfl)]
      · have := key _ _ _ h h'; linarith [hgap _ _ (Or.inr rfl) (Or.inl rfl)]
      · have := key _ _ _ h h'; linarith [hgap _ _ (Or.inr rfl) (Or.inr rfl)]

/-- S000067 has P000003. -/
@[pibase_trait]
theorem t2Space : T2Space IrrationalSlope := by
  refine t2Space_iff_disjoint_nhds.2 fun x y hxy => ?_
  obtain ⟨ε, hε, hd⟩ := exists_disjoint_N (nonneg x) (nonneg y) (fun h => hxy (pt_injective h))
  rw [(hasBasis_nhds x).disjoint_iff (hasBasis_nhds y)]
  exact ⟨ε, hε, ε, hε, hd.preimage _⟩


/-- Horizontal translation by a rational number. -/
def shiftPt (t : ℚ) (p : ℚ × ℚ) : ℚ × ℚ := (p.1 + t, p.2)

theorem N_shift (t : ℚ) {p q : ℚ × ℚ} {ε : ℝ} (h : q ∈ N p ε) :
    shiftPt t q ∈ N (shiftPt t p) ε := by
  have e : ∀ r : ℚ × ℚ, aL (shiftPt t r) = aL r + t := fun r => by simp [aL, shiftPt]; ring
  have e' : ∀ r : ℚ × ℚ, aR (shiftPt t r) = aR r + t := fun r => by simp [aR, shiftPt]; ring
  rcases h with rfl | ⟨h0, h1 | h1⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨h0, Or.inl ?_⟩
    rw [e]; simp only [shiftPt]; push_cast
    rw [show (q.1 : ℝ) + t - (aL p + t) = q.1 - aL p by ring]; exact h1
  · refine Or.inr ⟨h0, Or.inr ?_⟩
    rw [e']; simp only [shiftPt]; push_cast
    rw [show (q.1 : ℝ) + t - (aR p + t) = q.1 - aR p by ring]; exact h1

/-- Horizontal translation by `t`. -/
def shift (t : ℚ) (x : IrrationalSlope) : IrrationalSlope :=
  mk (shiftPt t (pt x)) (nonneg x)

theorem continuous_shift (t : ℚ) : Continuous (shift t) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, (hasBasis_nhds x).tendsto_iff (hasBasis_nhds (shift t x))]
  intro ε hε
  exact ⟨ε, hε, fun y hy => N_shift t hy⟩

/-- S000067 has P000089 false. -/
@[pibase_trait]
theorem not_fixedPointProperty : ¬FixedPointProperty IrrationalSlope := by
  intro h
  let f : IrrationalSlope ≃ₜ IrrationalSlope :=
    { toFun := shift 1
      invFun := shift (-1)
      left_inv := fun x => pt_injective (by simp [shift, shiftPt])
      right_inv := fun x => pt_injective (by simp [shift, shiftPt])
      continuous_toFun := continuous_shift 1
      continuous_invFun := continuous_shift (-1) }
  obtain ⟨x, hx⟩ := h.exists_fixed f.toContinuousMap
  have := congrArg (fun y => (pt y).1) hx
  simp [f, shift, shiftPt] at this


theorem mem_closure_N {z p : ℚ × ℚ} (hz : 0 ≤ z.2) {ε a b : ℝ} (ha : a = aL z ∨ a = aR z)
    (hb : b = aL p ∨ b = aR p) (h : |a - b| < ε) : mk z hz ∈ closure (pt ⁻¹' N p ε) := by
  rw [mem_closure_iff_nhds_basis (hasBasis_nhds (mk z hz))]
  intro η hη
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
    (show a - min η (ε - |a - b|) < a + min η (ε - |a - b|) by
      have : 0 < min η (ε - |a - b|) := lt_min hη (by linarith)
      linarith)
  have hd : |(r : ℝ) - a| < min η (ε - |a - b|) := by
    rw [abs_lt]; constructor <;> linarith
  have hd1 := hd.trans_le (min_le_left _ _)
  have hd2 := hd.trans_le (min_le_right _ _)
  refine ⟨mk (r, 0) le_rfl, Or.inr ⟨rfl, ?_⟩, Or.inr ⟨rfl, ?_⟩⟩
  · have : |(r : ℝ) - b| < ε := by
      calc |(r : ℝ) - b| = |((r : ℝ) - a) + (a - b)| := by ring_nf
        _ ≤ |(r : ℝ) - a| + |a - b| := abs_add_le _ _
        _ < ε := by linarith
    rcases hb with rfl | rfl
    · exact Or.inl this
    · exact Or.inr this
  · rcases ha with rfl | rfl
    · exact Or.inl hd1
    · exact Or.inr hd1

theorem sqrt3_gt : 1 < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

/-- S000067 has P000010 false. -/
@[pibase_trait]
theorem not_semiregularSpace : ¬SemiregularSpace IrrationalSlope := by
  rintro ⟨B, hB, hreg⟩
  have hp0 : (0 : ℚ) ≤ ((0 : ℚ), (1 : ℚ)).2 := by norm_num
  set p : IrrationalSlope := mk (0, 1) hp0 with hp
  have hpU : p ∈ (pt ⁻¹' N (pt p) 1 : Set IrrationalSlope) := Or.inl rfl
  obtain ⟨v, hvB, hpv, hvU⟩ := hB.exists_subset_of_mem_open hpU (isOpen_N _ (nonneg p) one_pos)
  obtain ⟨δ, hδ, hδv⟩ := (hasBasis_nhds p).mem_iff.1 (hB.isOpen hvB |>.mem_nhds hpv)
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 2 by positivity)
  have hz0 : (0 : ℚ) ≤ ((0 : ℚ), 1 + s).2 := by
    have : (0 : ℚ) < s := by exact_mod_cast hs1
    simp; linarith
  set z : IrrationalSlope := mk (0, 1 + s) hz0 with hz
  have hfoot : |aL (pt z) - aL (pt p)| < δ / 2 ∧ |aR (pt z) - aR (pt p)| < δ / 2 := by
    have h3 := sqrt3_gt
    have hs0 : (0 : ℝ) < s := hs1
    have e1 : aL (pt z) - aL (pt p) = -(s / Real.sqrt 3) := by
      simp [aL, hz, hp]; field_simp; ring
    have e2 : aR (pt z) - aR (pt p) = s / Real.sqrt 3 := by
      simp [aR, hz, hp]; field_simp; ring
    have h4 : (s : ℝ) / Real.sqrt 3 < s := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    rw [e1, e2, abs_neg, abs_of_pos (by positivity)]
    exact ⟨h4.trans hs2, h4.trans hs2⟩
  have hs0 : (0 : ℚ) < s := by exact_mod_cast hs1
  have hzcl : ∀ y : IrrationalSlope, y ∈ pt ⁻¹' N (pt z) (δ / 2) → y ∈ closure v := by
    intro y hy
    rcases hy with hy | ⟨hy0, hy | hy⟩
    · have : y = z := pt_injective hy
      rw [this]
      refine closure_mono hδv (mem_closure_N hz0 (a := aL (pt z)) (b := aL (pt p)) (Or.inl rfl)
        (Or.inl rfl) ?_)
      linarith [hfoot.1]
    · refine subset_closure (hδv (Or.inr ⟨hy0, Or.inl ?_⟩))
      calc |((pt y).1 : ℝ) - aL (pt p)| = |((pt y).1 - aL (pt z)) + (aL (pt z) - aL (pt p))| := by
            ring_nf
        _ ≤ |((pt y).1 : ℝ) - aL (pt z)| + |aL (pt z) - aL (pt p)| := abs_add_le _ _
        _ < δ := by linarith [hfoot.1]
    · refine subset_closure (hδv (Or.inr ⟨hy0, Or.inr ?_⟩))
      calc |((pt y).1 : ℝ) - aR (pt p)| = |((pt y).1 - aR (pt z)) + (aR (pt z) - aR (pt p))| := by
            ring_nf
        _ ≤ |((pt y).1 : ℝ) - aR (pt z)| + |aR (pt z) - aR (pt p)| := abs_add_le _ _
        _ < δ := by linarith [hfoot.2]
  have hzint : z ∈ interior (closure v) :=
    mem_interior.2 ⟨_, hzcl, isOpen_N _ (nonneg z) (by positivity), Or.inl rfl⟩
  rw [hreg v hvB] at hzint
  rcases hvU hzint with h | ⟨h, -⟩
  · have := congrArg Prod.snd h
    simp [hz, hp] at this
    linarith
  · simp [hz] at h
    linarith


theorem exists_foot_point {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ℚ × ℚ, 0 ≤ z.2 ∧ |aL z| < ε ∧ |aR z - 1| < ε := by
  have h3 := sqrt3_gt
  set e := min ε 1 with he
  have he0 : 0 < e := lt_min hε one_pos
  have he1 : e ≤ ε := min_le_left _ _
  have he2 : e ≤ 1 := min_le_right _ _
  obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn (show Real.sqrt 3 / 2 - e / 4 < Real.sqrt 3 / 2 + e / 4
    by linarith)
  obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (show (1 : ℝ) / 2 - e / 4 < 1 / 2 + e / 4 by linarith)
  have hd : |(v : ℝ) - Real.sqrt 3 / 2| < e / 4 := by rw [abs_lt]; constructor <;> linarith
  have hd' : |((v : ℝ) - Real.sqrt 3 / 2) / Real.sqrt 3| < e / 4 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < Real.sqrt 3)]
    exact lt_of_le_of_lt (div_le_self (abs_nonneg _) h3.le) hd
  rw [abs_lt] at hd'
  refine ⟨(u, v), ?_, ?_, ?_⟩
  · have : (0 : ℝ) ≤ v := by linarith
    exact_mod_cast this
  · have : aL (u, v) = ((u : ℝ) - 1 / 2) - ((v : ℝ) - Real.sqrt 3 / 2) / Real.sqrt 3 := by
      simp only [aL]; field_simp; ring
    rw [this, abs_lt]; constructor <;> linarith
  · have : aR (u, v) - 1 = ((u : ℝ) - 1 / 2) + ((v : ℝ) - Real.sqrt 3 / 2) / Real.sqrt 3 := by
      simp only [aR]; field_simp; ring
    rw [this, abs_lt]; constructor <;> linarith

/-- S000067 has P000004 false. -/
@[pibase_trait]
theorem not_t25Space : ¬T25Space IrrationalSlope := by
  intro H
  have hP : (0 : ℚ) ≤ ((0 : ℚ), (0 : ℚ)).2 := le_rfl
  have hQ : (0 : ℚ) ≤ ((1 : ℚ), (0 : ℚ)).2 := le_rfl
  obtain ⟨u, hu, v, hv, hd⟩ := exists_nhds_disjoint_closure
    (x := mk (0, 0) hP) (y := mk (1, 0) hQ) (fun h => by
      have := congrArg (fun x => (pt x).1) h
      simp at this)
  obtain ⟨ε₁, h₁, hu'⟩ := (hasBasis_nhds _).mem_iff.1 hu
  obtain ⟨ε₂, h₂, hv'⟩ := (hasBasis_nhds _).mem_iff.1 hv
  obtain ⟨z, hz0, hz1, hz2⟩ := exists_foot_point (lt_min h₁ h₂)
  have e1 : |aL z - aL (0, 0)| < ε₁ := by
    simpa [aL] using hz1.trans_le (min_le_left _ _)
  have e2 : |aR z - aR (1, 0)| < ε₂ := by
    simpa [aR] using hz2.trans_le (min_le_right _ _)
  have c1 := closure_mono hu' (mem_closure_N hz0 (a := aL z) (b := aL (0, 0)) (Or.inl rfl)
    (Or.inl rfl) e1)
  have c2 := closure_mono hv' (mem_closure_N hz0 (a := aR z) (b := aR (1, 0)) (Or.inr rfl)
    (Or.inr rfl) e2)
  exact Set.disjoint_left.1 hd c1 c2


/-- There is a rational point of the upper half plane whose two lines hit the axis near
prescribed (ordered) places, and which is different from a given point. -/
theorem exists_foot_point' {a b : ℝ} (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε) (w : ℚ × ℚ) :
    ∃ z : ℚ × ℚ, 0 ≤ z.2 ∧ z ≠ w ∧ |aL z - a| < ε ∧ |aR z - b| < ε := by
  have h3 := sqrt3_gt
  have h3' : 0 < Real.sqrt 3 := by linarith
  set u0 : ℝ := (a + b) / 2 with hu0
  set v0 : ℝ := Real.sqrt 3 * ((b - a) + ε) / 2 with hv0
  set τ : ℝ := ε / 8 with hτ
  have hv00 : Real.sqrt 3 * ε / 2 ≤ v0 := by
    rw [hv0]; nlinarith
  obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn (show v0 - τ < v0 + τ by rw [hτ]; linarith)
  obtain ⟨u1, hu1, hu1'⟩ := exists_rat_btwn (show u0 - τ < u0 + τ by rw [hτ]; linarith)
  obtain ⟨u2, hu2, hu2'⟩ := exists_rat_btwn (show (u1 : ℝ) < u0 + τ by exact hu1')
  have hvpos : (0 : ℝ) ≤ v := by
    have : Real.sqrt 3 * ε / 2 > τ := by rw [hτ]; nlinarith
    linarith
  suffices H : ∀ u : ℚ, u0 - τ < u → (u : ℝ) < u0 + τ →
      |aL (u, v) - a| < ε ∧ |aR (u, v) - b| < ε by
    have hvq : (0 : ℚ) ≤ v := by exact_mod_cast hvpos
    by_cases hw : (u1, v) = w
    · refine ⟨(u2, v), hvq, fun h => ?_, H u2 (by linarith) hu2'⟩
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.fst hw
      simp only at h1 h2
      have : (u1 : ℝ) = u2 := by rw [h2, ← h1]
      linarith
    · exact ⟨(u1, v), hvq, hw, H u1 hu1 hu1'⟩
  intro u hu hu'
  have hd : |(v : ℝ) - v0| < τ := by rw [abs_lt]; constructor <;> linarith
  have hd' : |((v : ℝ) - v0) / Real.sqrt 3| < τ := by
    rw [abs_div, abs_of_pos h3']
    exact lt_of_le_of_lt (div_le_self (abs_nonneg _) h3.le) hd
  rw [abs_lt] at hd'
  have hdu : |(u : ℝ) - u0| < τ := by rw [abs_lt]; constructor <;> linarith
  rw [abs_lt] at hdu
  have e1 : aL (u, v) - a = ((u : ℝ) - u0) - ((v : ℝ) - v0) / Real.sqrt 3 - ε / 2 := by
    simp only [aL, hu0, hv0]; field_simp; ring
  have e2 : aR (u, v) - b = ((u : ℝ) - u0) + ((v : ℝ) - v0) / Real.sqrt 3 + ε / 2 := by
    simp only [aR, hu0, hv0]; field_simp; ring
  rw [e1, e2, abs_lt, abs_lt]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hdu.1, hdu.2, hd'.1, hd'.2]


/-- The axis points of `s` accumulate at the real number `a`. -/
def Good (s : Set IrrationalSlope) (a : ℝ) : Prop :=
  ∀ η > 0, ∃ r : ℚ, mk (r, 0) le_rfl ∈ s ∧ |(r : ℝ) - a| < η

theorem mem_closure_N_inter {z p : ℚ × ℚ} (hz : 0 ≤ z.2) {ε a b : ℝ} (ha : a = aL z ∨ a = aR z)
    (hb : b = aL p ∨ b = aR p) (h : |a - b| < ε) {s : Set IrrationalSlope} (hs : Good s a) :
    mk z hz ∈ closure (pt ⁻¹' N p ε ∩ s) := by
  rw [mem_closure_iff_nhds_basis (hasBasis_nhds (mk z hz))]
  intro η hη
  obtain ⟨r, hrs, hr⟩ := hs (min η (ε - |a - b|)) (lt_min hη (by linarith))
  have hd1 := hr.trans_le (min_le_left _ _)
  have hd2 := hr.trans_le (min_le_right _ _)
  refine ⟨mk (r, 0) le_rfl, ⟨Or.inr ⟨rfl, ?_⟩, hrs⟩, Or.inr ⟨rfl, ?_⟩⟩
  · have : |(r : ℝ) - b| < ε := by
      calc |(r : ℝ) - b| = |((r : ℝ) - a) + (a - b)| := by ring_nf
        _ ≤ |(r : ℝ) - a| + |a - b| := abs_add_le _ _
        _ < ε := by linarith
    rcases hb with rfl | rfl
    · exact Or.inl this
    · exact Or.inr this
  · rcases ha with rfl | rfl
    · exact Or.inl hd1
    · exact Or.inr hd1

theorem isPreconnected_of_foot (s : Set IrrationalSlope) (f : ℚ × ℚ → ℝ) (w : ℚ × ℚ)
    (hf : ∀ p, f p = aL p ∨ f p = aR p)
    (hgood : ∀ p ∈ s, ∃ ε > 0, ∀ a : ℝ, |a - f (pt p)| < ε → Good s a)
    (hz : ∀ p ∈ s, ∀ q ∈ s, ∃ ε > 0, ∀ (z : ℚ × ℚ) (h0 : 0 ≤ z.2), z ≠ w →
      ((|aL z - f (pt p)| < ε ∧ |aR z - f (pt q)| < ε) ∨
        (|aL z - f (pt q)| < ε ∧ |aR z - f (pt p)| < ε)) → mk z h0 ∈ s) :
    IsPreconnected s := by
  intro u v hu hv hsuv ⟨p, hps, hpu⟩ ⟨q, hqs, hqv⟩
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  obtain ⟨ε1, h1, hN1⟩ := (hasBasis_nhds p).mem_iff.1 (hu.mem_nhds hpu)
  obtain ⟨ε2, h2, hN2⟩ := (hasBasis_nhds q).mem_iff.1 (hv.mem_nhds hqv)
  obtain ⟨g1, hg1, hG1⟩ := hgood p hps
  obtain ⟨g2, hg2, hG2⟩ := hgood q hqs
  obtain ⟨e3, he3, hZ⟩ := hz p hps q hqs
  set ε := min (min (min ε1 ε2) (min g1 g2)) e3 with hε
  have hε0 : 0 < ε := lt_min (lt_min (lt_min h1 h2) (lt_min hg1 hg2)) he3
  have hεa : ε ≤ ε1 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hεb : ε ≤ ε2 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hεc : ε ≤ g1 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hεd : ε ≤ g2 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hεe : ε ≤ e3 := min_le_right _ _
  -- the point `z`
  have key : ∃ (z : ℚ × ℚ) (h0 : 0 ≤ z.2), mk z h0 ∈ s ∧
      mk z h0 ∈ closure (pt ⁻¹' N (pt p) ε1 ∩ s) ∧ mk z h0 ∈ closure (pt ⁻¹' N (pt q) ε2 ∩ s) := by
    rcases le_total (f (pt p)) (f (pt q)) with hab | hab
    · obtain ⟨z, h0, hzw, hzl, hzr⟩ := exists_foot_point' hab hε0 w
      refine ⟨z, h0, hZ z h0 hzw (Or.inl ⟨hzl.trans_le hεe, hzr.trans_le hεe⟩), ?_, ?_⟩
      · exact mem_closure_N_inter h0 (a := aL z) (b := f (pt p)) (Or.inl rfl) (hf _)
          (hzl.trans_le hεa) (hG1 _ (hzl.trans_le hεc))
      · exact mem_closure_N_inter h0 (a := aR z) (b := f (pt q)) (Or.inr rfl) (hf _)
          (hzr.trans_le hεb) (hG2 _ (hzr.trans_le hεd))
    · obtain ⟨z, h0, hzw, hzl, hzr⟩ := exists_foot_point' hab hε0 w
      refine ⟨z, h0, hZ z h0 hzw (Or.inr ⟨hzl.trans_le hεe, hzr.trans_le hεe⟩), ?_, ?_⟩
      · exact mem_closure_N_inter h0 (a := aR z) (b := f (pt p)) (Or.inr rfl) (hf _)
          (hzr.trans_le hεa) (hG1 _ (hzr.trans_le hεc))
      · exact mem_closure_N_inter h0 (a := aL z) (b := f (pt q)) (Or.inl rfl) (hf _)
          (hzl.trans_le hεb) (hG2 _ (hzl.trans_le hεd))
  obtain ⟨z, h0, hzs, hc1, hc2⟩ := key
  have hc1' : mk z h0 ∈ closure (u ∩ s) :=
    closure_mono (inter_subset_inter_left _ hN1) hc1
  have hc2' : mk z h0 ∈ closure (v ∩ s) :=
    closure_mono (inter_subset_inter_left _ hN2) hc2
  rcases hsuv hzs with hzu | hzv
  · obtain ⟨y, hyu, hyv, hys⟩ := mem_closure_iff.1 hc2' u hu hzu
    have : y ∈ s ∩ (u ∩ v) := ⟨hys, hyu, hyv⟩
    rw [hne] at this
    exact this
  · obtain ⟨y, hyv, hyu, hys⟩ := mem_closure_iff.1 hc1' v hv hzv
    have : y ∈ s ∩ (u ∩ v) := ⟨hys, hyu, hyv⟩
    rw [hne] at this
    exact this

/-- S000067 has P000036. -/
@[pibase_trait]
theorem preconnectedSpace : PreconnectedSpace IrrationalSlope := by
  refine ⟨?_⟩
  refine isPreconnected_of_foot univ aL (0, 0) (fun _ => Or.inl rfl) (fun p _ => ⟨1, one_pos, ?_⟩)
    (fun p _ q _ => ⟨1, one_pos, fun z h0 _ _ => trivial⟩)
  intro a _ η hη
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show a - η < a + η by linarith)
  exact ⟨r, trivial, by rw [abs_lt]; constructor <;> linarith⟩

/-- S000067 has P000204 false. -/
@[pibase_trait]
theorem not_hasCutPoint : ¬HasCutPoint IrrationalSlope := by
  intro h
  obtain ⟨x0, hx0⟩ := h.exists_cutPoint
  apply hx0
  refine isPreconnected_of_foot {x0}ᶜ aL (pt x0) (fun _ => Or.inl rfl) (fun p _ => ⟨1, one_pos, ?_⟩)
    (fun p _ q _ => ⟨1, one_pos, fun z h0 hzw _ => ?_⟩)
  · intro a _ η hη
    obtain ⟨r1, hr1, hr1'⟩ := exists_rat_btwn (show a - η < a + η by linarith)
    obtain ⟨r2, hr2, hr2'⟩ := exists_rat_btwn (show (r1 : ℝ) < a + η by exact hr1')
    by_cases h : mk (r1, 0) le_rfl = x0
    · refine ⟨r2, ?_, by rw [abs_lt]; constructor <;> linarith⟩
      intro h'
      have : r1 = r2 := by
        have := congrArg (fun x => (pt x).1) (h.trans h'.symm)
        simpa using this
      have : (r1 : ℝ) = r2 := by exact_mod_cast this
      linarith
    · exact ⟨r1, h, by rw [abs_lt]; constructor <;> linarith⟩
  · intro h'
    exact hzw (congrArg pt (mem_singleton_iff.1 h'))


theorem sqrt2_irrational : Irrational (Real.sqrt 2) := by
  have := Nat.prime_two.irrational_sqrt
  simpa using this

theorem aL_le (p : ℚ × ℚ) (h : 0 ≤ p.2) : aL p ≤ p.1 := by
  have : (0 : ℝ) ≤ (p.2 : ℝ) / Real.sqrt 3 := by
    have : (0 : ℝ) ≤ p.2 := by exact_mod_cast h
    positivity
  simp only [aL]; linarith

theorem le_aR (p : ℚ × ℚ) (h : 0 ≤ p.2) : (p.1 : ℝ) ≤ aR p := by
  have : (0 : ℝ) ≤ (p.2 : ℝ) / Real.sqrt 3 := by
    have : (0 : ℝ) ≤ p.2 := by exact_mod_cast h
    positivity
  simp only [aR]; linarith

theorem aL_add_aR (z : ℚ × ℚ) : aL z + aR z = 2 * z.1 := by simp only [aL, aR]; ring

/-- The part of the space to the left of `√2`. -/
def X1 : Set IrrationalSlope := {x | ((pt x).1 : ℝ) < Real.sqrt 2}

/-- The part of the space to the right of `√2`. -/
def X2 : Set IrrationalSlope := {x | Real.sqrt 2 < ((pt x).1 : ℝ)}

theorem isPreconnected_X1 : IsPreconnected X1 := by
  refine isPreconnected_of_foot X1 aL (0, 0) (fun _ => Or.inl rfl) (fun p hp => ?_)
    (fun p hp q hq => ?_)
  · refine ⟨Real.sqrt 2 - (pt p).1, by simpa [X1] using hp, fun a ha η hη => ?_⟩
    have := aL_le _ (nonneg p)
    have ha' : a < Real.sqrt 2 := by rw [abs_lt] at ha; linarith [ha.2]
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show a - η < a by linarith)
    exact ⟨r, show (r : ℝ) < Real.sqrt 2 by linarith, by rw [abs_lt]; constructor <;> linarith⟩
  · have hp' : ((pt p).1 : ℝ) < Real.sqrt 2 := hp
    have hq' : ((pt q).1 : ℝ) < Real.sqrt 2 := hq
    refine ⟨min (Real.sqrt 2 - (pt p).1) (Real.sqrt 2 - (pt q).1), lt_min (by linarith)
      (by linarith), fun z h0 _ h => ?_⟩
    have m1 := min_le_left (Real.sqrt 2 - (pt p).1) (Real.sqrt 2 - (pt q).1)
    have m2 := min_le_right (Real.sqrt 2 - (pt p).1) (Real.sqrt 2 - (pt q).1)
    have l1 := aL_le _ (nonneg p)
    have l2 := aL_le _ (nonneg q)
    have := aL_add_aR z
    show ((z.1 : ℚ) : ℝ) < Real.sqrt 2
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_lt] at h1 h2 <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem isPreconnected_X2 : IsPreconnected X2 := by
  refine isPreconnected_of_foot X2 aR (0, 0) (fun _ => Or.inr rfl) (fun p hp => ?_)
    (fun p hp q hq => ?_)
  · refine ⟨(pt p).1 - Real.sqrt 2, by simpa [X2] using hp, fun a ha η hη => ?_⟩
    have := le_aR _ (nonneg p)
    have ha' : Real.sqrt 2 < a := by rw [abs_lt] at ha; linarith [ha.1]
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show a < a + η by linarith)
    exact ⟨r, show Real.sqrt 2 < (r : ℝ) by linarith, by rw [abs_lt]; constructor <;> linarith⟩
  · have hp' : Real.sqrt 2 < ((pt p).1 : ℝ) := hp
    have hq' : Real.sqrt 2 < ((pt q).1 : ℝ) := hq
    refine ⟨min ((pt p).1 - Real.sqrt 2) ((pt q).1 - Real.sqrt 2), lt_min (by linarith)
      (by linarith), fun z h0 _ h => ?_⟩
    have m1 := min_le_left ((pt p).1 - Real.sqrt 2) ((pt q).1 - Real.sqrt 2)
    have m2 := min_le_right ((pt p).1 - Real.sqrt 2) ((pt q).1 - Real.sqrt 2)
    have l1 := le_aR _ (nonneg p)
    have l2 := le_aR _ (nonneg q)
    have := aL_add_aR z
    show Real.sqrt 2 < ((z.1 : ℚ) : ℝ)
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_lt] at h1 h2 <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- S000067 has P000044 false. -/
@[pibase_trait]
theorem not_biconnectedSpace : ¬BiconnectedSpace IrrationalSlope := by
  intro h
  refine h.not_partition X1 X2 ?_ ?_ isPreconnected_X1 isPreconnected_X2 ?_ ?_
  · rw [Set.disjoint_left]
    intro x h1 h2
    have h1 : ((pt x).1 : ℝ) < Real.sqrt 2 := h1
    have h2 : Real.sqrt 2 < ((pt x).1 : ℝ) := h2
    linarith
  · ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true, X1, X2, mem_ofPred_eq]
    rcases lt_trichotomy ((pt x).1 : ℝ) (Real.sqrt 2) with h | h | h
    · exact Or.inl h
    · exact absurd ⟨(pt x).1, h⟩ sqrt2_irrational
    · exact Or.inr h
  · refine ⟨mk (0, 0) le_rfl, ?_, mk (1, 0) le_rfl, ?_, ?_⟩
    · show ((0 : ℚ) : ℝ) < Real.sqrt 2
      simp
    · show ((1 : ℚ) : ℝ) < Real.sqrt 2
      rw [Rat.cast_one, Real.lt_sqrt (by norm_num)]; norm_num
    · intro h; have := congrArg (fun x => (pt x).1) h; simp at this
  · refine ⟨mk (2, 0) le_rfl, ?_, mk (3, 0) le_rfl, ?_, ?_⟩
    · show Real.sqrt 2 < ((2 : ℚ) : ℝ)
      rw [Rat.cast_ofNat, Real.sqrt_lt' (by norm_num)]; norm_num
    · show Real.sqrt 2 < ((3 : ℚ) : ℝ)
      rw [Rat.cast_ofNat, Real.sqrt_lt' (by norm_num)]; norm_num
    · intro h; have := congrArg (fun x => (pt x).1) h; simp at this

end PiBase.IrrationalSlope

