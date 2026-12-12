module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.HasClosedDiscreteSubsetOfSizeContinuum
public import PiBase.Properties.StronglyChoquetSpace
public import PiBase.Properties.HasCutPoint
public import PiBase.Properties.HasCoarserSeparableMetrizableTopology
public import PiBase.Properties.DevelopableSpace
public import PiBase.Properties.SemimetrizableSpace
public import PiBase.Properties.FixedPointProperty
public import PiBase.Properties.HomogeneousSpace
public import PiBase.Properties.LocallyMetrizableSpace
public import PiBase.Properties.LocallyInjectivelyPathConnectedSpace
public import PiBase.Properties.InjectivelyPathConnectedSpace
public import PiBase.Properties.CountablyParacompactSpace
public import PiBase.Properties.PseudocompactSpace
public import PiBase.Properties.SemiregularSpace
public import PiBase.Spaces.DeletedDiameter

/-!
# Traits of `DeletedDiameter` (S000068)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.DeletedDiameter


/-- The generating family of the deleted diameter topology. -/
def gen : Set (Set (ℝ × ℝ)) :=
  {S | ∃ (a b ρ : ℝ), 0 < ρ ∧
      S = {p : (ℝ × ℝ) | (p.1 - a) ^ 2 + (p.2 - b) ^ 2 < ρ ^ 2 ∧
        ¬ (p.2 = b ∧ p.1 ≠ a)}}

/-- The point of the plane underlying a point of the deleted diameter space. -/
abbrev pt (x : DeletedDiameter) : ℝ × ℝ := WithTopology.ofTopology x

/-- Squared Euclidean distance. -/
def d2 (p q : ℝ × ℝ) : ℝ := (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2

theorem isOpen_pre {s : Set (ℝ × ℝ)} (h : s ∈ gen) : IsOpen (pt ⁻¹' s : Set DeletedDiameter) :=
  (WithTopology.isOpen_iff _).2 (isOpen_generateFrom_of_mem h)

/-- Every open set contains a Euclidean disc around each of its points, minus the part of the
horizontal diameter through the point. -/
theorem exists_punct {s : Set (ℝ × ℝ)}
    (h : GenerateOpen gen s) {p : ℝ × ℝ} (hp : p ∈ s) :
    ∃ ε > 0, ∀ q, d2 p q < ε ^ 2 → ¬ (q.2 = p.2 ∧ q.1 ≠ p.1) → q ∈ s := by
  induction h generalizing p with
  | basic s hs =>
    obtain ⟨a, b, ρ, hρ, rfl⟩ := hs
    by_cases hb : p.2 = b
    · have ha : p.1 = a := by by_contra h'; exact hp.2 ⟨hb, h'⟩
      refine ⟨ρ, hρ, fun q hq hq2 => ⟨?_, ?_⟩⟩
      · simpa [d2, ha, hb] using hq
      · rintro ⟨h1, h2⟩; exact hq2 ⟨by rw [h1, hb], by rw [ha]; exact h2⟩
    · have hO : IsOpen {q : ℝ × ℝ | (q.1 - a) ^ 2 + (q.2 - b) ^ 2 < ρ ^ 2 ∧ q.2 ≠ b} :=
        (isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1 - a) ^ 2 + (q.2 - b) ^ 2)
          continuous_const).inter
        (isOpen_ne_fun (by fun_prop : Continuous fun q : ℝ × ℝ => q.2) continuous_const)
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hO p ⟨hp.1, hb⟩
      refine ⟨ε, hε, fun q hq _ => ?_⟩
      have : q ∈ Metric.ball p ε := by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
        unfold d2 at hq
        constructor
        · exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (q.2 - p.2)]) hε.le
        · exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (q.1 - p.1)]) hε.le
      obtain ⟨h1, h2⟩ := hsub this
      exact ⟨h1, fun h => h2 h.1⟩
  | univ => exact ⟨1, one_pos, fun _ _ _ => trivial⟩
  | inter s t _ _ ihs iht =>
    obtain ⟨ε₁, h₁, H₁⟩ := ihs hp.1
    obtain ⟨ε₂, h₂, H₂⟩ := iht hp.2
    refine ⟨min ε₁ ε₂, lt_min h₁ h₂, fun q hq hq2 => ⟨H₁ q ?_ hq2, H₂ q ?_ hq2⟩⟩
    · exact hq.trans_le (pow_le_pow_left₀ (lt_min h₁ h₂).le (min_le_left _ _) 2)
    · exact hq.trans_le (pow_le_pow_left₀ (lt_min h₁ h₂).le (min_le_right _ _) 2)
  | sUnion S _ ih =>
    obtain ⟨t, ht, hpt⟩ := hp
    obtain ⟨ε, hε, H⟩ := ih t ht hpt
    exact ⟨ε, hε, fun q hq hq2 => ⟨t, ht, H q hq hq2⟩⟩

theorem exists_punct' {s : Set (ℝ × ℝ)} (h : IsOpen (pt ⁻¹' s : Set DeletedDiameter))
    {p : ℝ × ℝ} (hp : p ∈ s) :
    ∃ ε > 0, ∀ q, d2 p q < ε ^ 2 → ¬ (q.2 = p.2 ∧ q.1 ≠ p.1) → q ∈ s :=
  exists_punct h hp

/-- The topology of the deleted diameter space is finer than the Euclidean one. -/
theorem continuous_pt : Continuous (pt : DeletedDiameter → ℝ × ℝ) := by
  refine continuous_def.2 fun V hV => ?_
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hV _ hx
  refine ⟨pt ⁻¹' {q : ℝ × ℝ | (q.1 - (pt x).1) ^ 2 + (q.2 - (pt x).2) ^ 2 < ε ^ 2 ∧
    ¬ (q.2 = (pt x).2 ∧ q.1 ≠ (pt x).1)}, ?_, ?_, ?_⟩
  · intro y hy
    apply hsub
    obtain ⟨h1, -⟩ := hy
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
    constructor
    · exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg ((pt y).2 - (pt x).2)]) hε.le
    · exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg ((pt y).1 - (pt x).1)]) hε.le
  · exact isOpen_pre ⟨_, _, _, hε, rfl⟩
  · refine ⟨by simpa using pow_pos hε 2, ?_⟩
    simp


/-- Build a point of the deleted diameter space from a point of the plane. -/
abbrev mk (p : ℝ × ℝ) : DeletedDiameter := WithTopology.toTopology _ p

theorem pt_mk (p : ℝ × ℝ) : pt (mk p) = p := rfl

theorem mk_pt (x : DeletedDiameter) : mk (pt x) = x := rfl

theorem pt_injective : Function.Injective (pt : DeletedDiameter → ℝ × ℝ) :=
  WithTopology.ofTopology_injective _

/-- A point on the horizontal line of height `c` at distance `< r` of `w`, not on the line
`y = w.2`... more precisely, a nonzero vertical shift avoiding a given value. -/
theorem exists_shift (w : ℝ × ℝ) (c r : ℝ) (hr : 0 < r) :
    ∃ t, 0 < t ∧ t < r ∧ w.2 + t ≠ c := by
  by_cases h : w.2 + r / 2 = c
  · exact ⟨r / 3, by positivity, by linarith, by intro h'; linarith⟩
  · exact ⟨r / 2, by positivity, by linarith, h⟩

theorem sup_ball_sub {w z : ℝ × ℝ} {δ : ℝ} (h1 : |z.1 - w.1| < δ) (h2 : |z.2 - w.2| < δ) :
    z ∈ Metric.ball w δ := by
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
  exact ⟨h1, h2⟩

/-- S000068 has P000022 false. -/
@[pibase_trait]
theorem not_pseudocompactSpace : ¬PseudocompactSpace DeletedDiameter := by
  intro h
  obtain ⟨C, hC⟩ := h.bounded ⟨fun x => (pt x).1, continuous_fst.comp continuous_pt⟩
  have := hC (mk (|C| + 1, 0))
  simp only [ContinuousMap.coe_mk, pt_mk] at this
  rw [abs_of_nonneg (by positivity)] at this
  linarith [le_abs_self C]

/-- S000068 has P000026. -/
@[pibase_trait]
theorem separableSpace : TopologicalSpace.SeparableSpace DeletedDiameter := by
  refine ⟨⟨Set.range fun r : ℚ × ℚ => mk ((r.1 : ℝ), (r.2 : ℝ)), countable_range _, ?_⟩⟩
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, H⟩ := exists_punct' (s := pt '' U) (by rwa [pt_injective.preimage_image])
    ⟨x, hx, rfl⟩
  obtain ⟨r2, h21, h22⟩ := exists_rat_btwn (show (pt x).2 + ε / 4 < (pt x).2 + ε / 2 by linarith)
  obtain ⟨r1, h11, h12⟩ := exists_rat_btwn (show (pt x).1 < (pt x).1 + ε / 2 by linarith)
  have hq := H ((r1 : ℝ), (r2 : ℝ)) (by
    unfold d2
    simp only
    nlinarith) (by
    rintro ⟨h, -⟩
    simp only at h
    linarith)
  obtain ⟨y, hy, hyq⟩ := hq
  exact ⟨y, hy, ⟨r1, r2⟩, pt_injective hyq.symm⟩


/-- The generating discs with the horizontal diameter removed. -/
def disc (a b ρ : ℝ) : Set (ℝ × ℝ) :=
  {p : (ℝ × ℝ) | (p.1 - a) ^ 2 + (p.2 - b) ^ 2 < ρ ^ 2 ∧ ¬ (p.2 = b ∧ p.1 ≠ a)}

theorem isOpen_disc {a b ρ : ℝ} (hρ : 0 < ρ) : IsOpen (pt ⁻¹' disc a b ρ : Set DeletedDiameter) :=
  isOpen_pre ⟨a, b, ρ, hρ, rfl⟩

theorem translate_continuous (t : ℝ × ℝ) :
    Continuous fun x : DeletedDiameter => mk (pt x + t) := by
  have hg : Continuous[generateFrom gen, generateFrom gen] (fun p : ℝ × ℝ => p + t) := by
    apply continuous_generateFrom_iff.2
    rintro S ⟨a, b, ρ, hρ, rfl⟩
    have : (fun p : ℝ × ℝ => p + t) ⁻¹' {p | (p.1 - a) ^ 2 + (p.2 - b) ^ 2 < ρ ^ 2 ∧
          ¬ (p.2 = b ∧ p.1 ≠ a)} = disc (a - t.1) (b - t.2) ρ := by
      ext x
      simp only [disc, mem_preimage, mem_ofPred_eq, Prod.fst_add, Prod.snd_add]
      have e1 : x.1 + t.1 - a = x.1 - (a - t.1) := by ring
      have e2 : x.2 + t.2 - b = x.2 - (b - t.2) := by ring
      have e3 : x.1 + t.1 = a ↔ x.1 = a - t.1 := (eq_sub_iff_add_eq).symm
      have e4 : x.2 + t.2 = b ↔ x.2 = b - t.2 := (eq_sub_iff_add_eq).symm
      simp only [e1, e2, e3, e4, ne_eq]
    rw [this]
    exact isOpen_generateFrom_of_mem ⟨_, _, ρ, hρ, rfl⟩
  refine ⟨fun V hV => ?_⟩
  have h1 : IsOpen[generateFrom gen] (WithTopology.toTopology (generateFrom gen) ⁻¹' V) :=
    (WithTopology.isOpen_iff _).1 hV
  exact (WithTopology.isOpen_iff _).2
    (@Continuous.isOpen_preimage _ _ (generateFrom gen) (generateFrom gen) _ hg _ h1)

/-- Translation by `t`. -/
def translate (t : ℝ × ℝ) : DeletedDiameter ≃ₜ DeletedDiameter where
  toFun x := mk (pt x + t)
  invFun x := mk (pt x + -t)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := translate_continuous t
  continuous_invFun := translate_continuous (-t)

/-- S000068 has P000086. -/
@[pibase_trait]
theorem homogeneousSpace : HomogeneousSpace DeletedDiameter :=
  ⟨fun a b => ⟨translate (pt b - pt a), pt_injective (by simp [translate])⟩⟩

/-- S000068 has P000089 false. -/
@[pibase_trait]
theorem not_fixedPointProperty : ¬FixedPointProperty DeletedDiameter := by
  intro h
  obtain ⟨x, hx⟩ := h.exists_fixed (translate (1, 0)).toContinuousMap
  have := congrArg pt hx
  simp [translate] at this

/-- S000068 has P000166. -/
@[pibase_trait]
theorem hasCoarserSeparableMetrizableTopology :
    HasCoarserSeparableMetrizableTopology DeletedDiameter := by
  refine ⟨⟨TopologicalSpace.induced pt inferInstance, ?_, ?_, ?_⟩⟩
  · exact continuous_iff_le_induced.1 continuous_pt
  · let := TopologicalSpace.induced (pt : DeletedDiameter → ℝ × ℝ) inferInstance
    have hind : Topology.IsInducing (pt : DeletedDiameter → ℝ × ℝ) := ⟨rfl⟩
    have := hind.secondCountableTopology
    infer_instance
  · let := TopologicalSpace.induced (pt : DeletedDiameter → ℝ × ℝ) inferInstance
    have hind : Topology.IsInducing (pt : DeletedDiameter → ℝ × ℝ) := ⟨rfl⟩
    exact (Topology.IsEmbedding.mk hind pt_injective).metrizableSpace

/-- S000068 has P000227. -/
@[pibase_trait]
theorem hasClosedDiscreteSubsetOfSizeContinuum :
    HasClosedDiscreteSubsetOfSizeContinuum DeletedDiameter := by
  refine ⟨⟨{x | (pt x).2 = 0}, ?_, ?_, ?_⟩⟩
  · exact isClosed_eq (continuous_snd.comp continuous_pt) continuous_const
  · rw [discreteTopology_iff_isOpen_singleton]
    intro ⟨x, hx⟩
    rw [isOpen_induced_iff]
    refine ⟨pt ⁻¹' disc (pt x).1 0 1, isOpen_disc one_pos, ?_⟩
    ext ⟨y, hy⟩
    simp only [mem_preimage, disc, mem_ofPred_eq, mem_singleton_iff, Subtype.mk.injEq]
    simp only [mem_ofPred_eq] at hx hy
    constructor
    · rintro ⟨-, h⟩
      apply pt_injective
      ext
      · by_contra h'; exact h ⟨hy, h'⟩
      · rw [hx, hy]
    · rintro rfl
      simp [hy]
  · rw [← Cardinal.mk_real]
    refine Cardinal.mk_congr ⟨fun x => (pt x.1).1, fun r => ⟨mk (r, 0), rfl⟩, ?_, ?_⟩
    · rintro ⟨x, hx⟩
      apply Subtype.ext
      apply pt_injective
      ext
      · rfl
      · exact hx.symm
    · intro r; rfl


/-- The (Euclidean) open disc, as a subset of the deleted diameter space. -/
theorem isOpen_ball (p : ℝ × ℝ) (ε : ℝ) :
    IsOpen (pt ⁻¹' {q : ℝ × ℝ | d2 p q < ε ^ 2} : Set DeletedDiameter) := by
  apply IsOpen.preimage continuous_pt
  exact isOpen_lt (by unfold d2; fun_prop) continuous_const

/-- A deleted diameter open set containing a point also contains points above it, close to it,
and avoiding a given height. -/
theorem exists_mem_punct {p w : ℝ × ℝ} {U : Set (ℝ × ℝ)} {ε : ℝ} (hε : 0 < ε)
    (H : ∀ q, d2 p q < ε ^ 2 → ¬ (q.2 = p.2 ∧ q.1 ≠ p.1) → q ∈ U) (hw : d2 p w < ε ^ 2)
    {O : Set (ℝ × ℝ)} (hO : IsOpen (pt ⁻¹' O : Set DeletedDiameter)) (hwO : w ∈ O) :
    (U ∩ O).Nonempty := by
  obtain ⟨ε', hε', H'⟩ := exists_punct' hO hwO
  have hopen : IsOpen {q : ℝ × ℝ | d2 p q < ε ^ 2} :=
    isOpen_lt (by unfold d2; fun_prop) continuous_const
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hopen w hw
  obtain ⟨t, ht0, htδ, htp⟩ := exists_shift w p.2 (min δ ε') (lt_min hδ hε')
  have hz : (w.1, w.2 + t) ∈ Metric.ball w δ :=
    sup_ball_sub (by simp [hδ]) (by
      simp only [add_sub_cancel_left]
      rw [abs_of_pos ht0]; exact htδ.trans_le (min_le_left _ _))
  refine ⟨(w.1, w.2 + t), H _ (hsub hz) ?_, H' _ ?_ ?_⟩
  · rintro ⟨h, -⟩; exact htp h
  · unfold d2; simp only [sub_self, ne_eq, zero_pow, add_sub_cancel_left, zero_add]
    nlinarith [min_le_right δ ε', lt_min hδ hε']
  · rintro ⟨h, -⟩; simp at h; linarith

/-- S000068 has P000010 false. -/
@[pibase_trait]
theorem not_semiregularSpace : ¬SemiregularSpace DeletedDiameter := by
  rintro ⟨B, hB, hreg⟩
  set p : ℝ × ℝ := (0, 0) with hp
  have hpU : mk p ∈ (pt ⁻¹' disc 0 0 1 : Set DeletedDiameter) := by simp [disc, hp]
  obtain ⟨v, hvB, hpv, hvU⟩ := hB.exists_subset_of_mem_open hpU (isOpen_disc one_pos)
  have hvo : IsOpen v := hB.isOpen hvB
  obtain ⟨ε, hε, H⟩ := exists_punct' (s := pt '' v) (by rwa [pt_injective.preimage_image])
    ⟨mk p, hpv, rfl⟩
  have hW : (pt ⁻¹' {q : ℝ × ℝ | d2 p q < ε ^ 2} : Set DeletedDiameter) ⊆ closure v := by
    intro w hw
    rw [mem_closure_iff]
    intro O hO hwO
    obtain ⟨z, hz1, hz2⟩ := exists_mem_punct (U := pt '' v) (p := p) (w := pt w) hε
      (fun q h1 h2 => H q h1 h2) hw (O := pt '' O) (by rwa [pt_injective.preimage_image])
      ⟨w, hwO, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hz1
    obtain ⟨y, hy, hyx⟩ := hz2
    obtain rfl := pt_injective hyx
    exact ⟨y, hy, hx⟩
  have hsub : (pt ⁻¹' {q : ℝ × ℝ | d2 p q < ε ^ 2} : Set DeletedDiameter) ⊆ v := by
    rw [← hreg v hvB]
    exact interior_maximal hW (isOpen_ball p ε)
  have := hvU (hsub (a := mk (ε / 2, 0)) (by
    simp only [mem_preimage, mem_ofPred_eq, pt_mk, d2, hp]
    nlinarith))
  simp [disc] at this
  linarith

/-- The semimetric on the plane inducing the deleted diameter topology. -/
noncomputable def semi (p q : ℝ × ℝ) : ℝ :=
  if p = q then 0 else if p.2 = q.2 then 1 else Real.sqrt (d2 p q)

theorem semi_nonneg (p q : ℝ × ℝ) : 0 ≤ semi p q := by
  unfold semi; split_ifs <;> first | exact le_rfl | exact zero_le_one | exact Real.sqrt_nonneg _

theorem semi_eq_zero {p q : ℝ × ℝ} : semi p q = 0 ↔ p = q := by
  unfold semi
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1]
  · have : 0 < d2 p q := by
      unfold d2
      have h3 : q.2 - p.2 ≠ 0 := fun h => h2 (by linarith)
      have : (q.2 - p.2) ^ 2 > 0 := by positivity
      nlinarith [sq_nonneg (q.1 - p.1)]
    simp [h1, (Real.sqrt_pos.2 this).ne']

theorem semi_comm (p q : ℝ × ℝ) : semi p q = semi q p := by
  have : d2 p q = d2 q p := by unfold d2; ring
  unfold semi
  simp only [this, eq_comm (a := p), eq_comm (a := p.2)]

/-- S000068 has P000102. -/
@[pibase_trait]
theorem semimetrizableSpace : SemimetrizableSpace DeletedDiameter := by
  refine ⟨⟨fun x y => semi (pt x) (pt y), fun _ _ => semi_nonneg _ _, fun x y => ?_,
    fun x y => semi_comm _ _, fun x => ?_⟩⟩
  · rw [semi_eq_zero]; exact pt_injective.eq_iff
  · rw [Filter.hasBasis_iff]
    intro s
    rw [mem_nhds_iff]
    constructor
    · rintro ⟨U, hUs, hU, hxU⟩
      obtain ⟨ε, hε, H⟩ := exists_punct' (s := pt '' U)
        (by rwa [pt_injective.preimage_image]) ⟨x, hxU, rfl⟩
      refine ⟨min ε 1, lt_min hε one_pos, fun y hy => hUs ?_⟩
      simp only [mem_ofPred_eq, semi] at hy
      by_cases h1 : pt x = pt y
      · rw [← pt_injective h1]; exact hxU
      by_cases h2 : (pt x).2 = (pt y).2
      · simp only [h1, h2, ite_true, ite_false] at hy
        linarith [min_le_right ε 1]
      · simp only [h1, h2, ite_false] at hy
        have := (Real.sqrt_lt' (lt_min hε one_pos)).1 hy
        obtain ⟨z, hz, hzy⟩ := H (pt y)
          (this.trans_le (pow_le_pow_left₀ (lt_min hε one_pos).le (min_le_left _ _) 2))
          (fun h => h2 h.1.symm)
        rwa [← pt_injective hzy]
    · rintro ⟨ε, hε, hsub⟩
      refine ⟨pt ⁻¹' disc (pt x).1 (pt x).2 (min ε 1), fun y hy => hsub ?_, isOpen_disc
        (lt_min hε one_pos), by simp [disc, lt_min hε one_pos]⟩
      obtain ⟨hy1, hy2⟩ := hy
      simp only [mem_ofPred_eq, semi]
      by_cases h1 : pt x = pt y
      · simp [h1, hε]
      by_cases h2 : (pt x).2 = (pt y).2
      · exfalso
        apply hy2
        refine ⟨h2.symm, fun h => h1 ?_⟩
        ext
        · exact h.symm
        · exact h2
      · simp only [h1, h2, ite_false]
        rw [Real.sqrt_lt' hε]
        exact lt_of_lt_of_le (by unfold d2; exact hy1)
          (pow_le_pow_left₀ (lt_min hε one_pos).le (min_le_left _ _) 2)


/-- A map into the plane that is Euclidean-continuous, and such that near each point the values
are either equal to the value at that point or at a different height, is continuous for the
deleted diameter topology. -/
theorem continuous_mk_comp {X : Type*} [TopologicalSpace X] (g : X → ℝ × ℝ) (hg : Continuous g)
    (h : ∀ x, ∀ᶠ y in 𝓝 x, g y = g x ∨ (g y).2 ≠ (g x).2) :
    Continuous fun x => mk (g x) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_def]
  intro s hs
  obtain ⟨U, hUs, hU, hxU⟩ := mem_nhds_iff.1 hs
  obtain ⟨ε, hε, H⟩ := exists_punct' (s := pt '' U) (by rwa [pt_injective.preimage_image])
    ⟨_, hxU, rfl⟩
  have hopen : IsOpen {q : ℝ × ℝ | d2 (g x) q < ε ^ 2} :=
    isOpen_lt (by unfold d2; fun_prop) continuous_const
  have h1 : ∀ᶠ y in 𝓝 x, g y ∈ {q : ℝ × ℝ | d2 (g x) q < ε ^ 2} :=
    hg.continuousAt.eventually (hopen.mem_nhds (by simpa [d2] using pow_pos hε 2))
  filter_upwards [h x, h1] with y hy1 hy2
  obtain ⟨z, hz, hzy⟩ := H (g y) hy2 (by
    rintro ⟨h2, h3⟩
    rcases hy1 with h4 | h4
    · exact h3 (by rw [h4])
    · exact h4 h2)
  exact hUs (by simpa [← pt_injective hzy] using hz)

/-- A path between two points of the plane, given by a Euclidean-continuous injective map. -/
def pathOf (g : unitInterval → ℝ × ℝ) (hg : Continuous g)
    (h : ∀ x, ∀ᶠ y in 𝓝 x, g y = g x ∨ (g y).2 ≠ (g x).2) :
    Path (mk (g 0)) (mk (g 1)) where
  toFun t := mk (g t)
  continuous_toFun := continuous_mk_comp g hg h
  source' := rfl
  target' := rfl

theorem tent_cond (s : unitInterval) :
    ∀ᶠ t in 𝓝 s, t = s ∨ |1 - 2 * (t : ℝ)| ≠ |1 - 2 * (s : ℝ)| := by
  by_cases hs : (s : ℝ) = 1 - s
  · refine Filter.Eventually.of_forall fun t => ?_
    by_cases ht : t = s
    · exact Or.inl ht
    · right
      intro h'
      rcases abs_eq_abs.1 h' with h | h
      · exact ht (Subtype.ext (by linarith))
      · exact ht (Subtype.ext (by linarith))
  · have : ∀ᶠ t : unitInterval in 𝓝 s, (t : ℝ) ≠ 1 - s :=
      (isOpen_ne_fun continuous_subtypeVal (continuous_const (y := (1 : ℝ) - s))).mem_nhds hs
    filter_upwards [this] with t ht
    by_cases ht' : t = s
    · exact Or.inl ht'
    · right
      intro h'
      rcases abs_eq_abs.1 h' with h | h
      · exact ht' (Subtype.ext (by linarith))
      · exact ht (by linarith)

/-- S000068 has P000038. -/
@[pibase_trait]
theorem injectivelyPathConnectedSpace : InjectivelyPathConnectedSpace DeletedDiameter := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p, x = mk p := ⟨pt x, rfl⟩
  obtain ⟨q, rfl⟩ : ∃ q, y = mk q := ⟨pt y, rfl⟩
  have hpq : p ≠ q := fun h => hxy (by rw [h])
  by_cases hh : p.2 = q.2
  · have h1 : p.1 ≠ q.1 := fun h => hpq (Prod.ext h hh)
    let g : unitInterval → ℝ × ℝ := fun t =>
      (p.1 + t * (q.1 - p.1), p.2 + 1 - |1 - 2 * (t : ℝ)|)
    have hg : Continuous g := by fun_prop
    have hcond : ∀ s, ∀ᶠ t in 𝓝 s, g t = g s ∨ (g t).2 ≠ (g s).2 := by
      intro s
      filter_upwards [tent_cond s] with t ht
      rcases ht with ht | ht
      · exact Or.inl (by rw [ht])
      · right
        intro h
        apply ht
        simp only [g] at h
        linarith
    have e0 : g 0 = p := by ext <;> simp [g, hh]
    have e1 : g 1 = q := by ext <;> norm_num [g, hh]
    have hinj : Function.Injective g := by
      intro s t hst
      have := congrArg Prod.fst hst
      simp only [g] at this
      have : (s : ℝ) = t := by
        have h2 : (s : ℝ) * (q.1 - p.1) = t * (q.1 - p.1) := by linarith
        exact mul_right_cancel₀ (sub_ne_zero.2 h1.symm) h2
      exact Subtype.ext this
    exact ⟨(pathOf g hg hcond).cast (by rw [e0]) (by rw [e1]),
      fun s t hst => hinj (congrArg pt hst)⟩
  · let g : unitInterval → ℝ × ℝ := fun t =>
      (p.1 + t * (q.1 - p.1), p.2 + t * (q.2 - p.2))
    have hg : Continuous g := by fun_prop
    have hne : q.2 - p.2 ≠ 0 := fun h => hh (by linarith)
    have hinj : ∀ s t, (g s).2 = (g t).2 → s = t := by
      intro s t hst
      simp only [g] at hst
      have : (s : ℝ) = t := by
        have h2 : (s : ℝ) * (q.2 - p.2) = t * (q.2 - p.2) := by linarith
        exact mul_right_cancel₀ hne h2
      exact Subtype.ext this
    have hcond : ∀ s, ∀ᶠ t in 𝓝 s, g t = g s ∨ (g t).2 ≠ (g s).2 := fun s =>
      Filter.Eventually.of_forall fun t => by
        by_cases h : t = s
        · exact Or.inl (by rw [h])
        · exact Or.inr fun h' => h (hinj _ _ h')
    have e0 : g 0 = p := by ext <;> simp [g]
    have e1 : g 1 = q := by ext <;> simp [g]
    refine ⟨(pathOf g hg hcond).cast (by rw [e0]) (by rw [e1]), fun s t hst => ?_⟩
    exact hinj _ _ (congrArg Prod.snd (congrArg pt hst))


/-- The segment between two points of the plane at different heights, as a subset of the
deleted diameter space. -/
def seg (a b : ℝ × ℝ) : Set DeletedDiameter :=
  range fun s : unitInterval => mk (a + (s : ℝ) • (b - a))

theorem mem_seg_left (a b : ℝ × ℝ) : mk a ∈ seg a b := ⟨0, by simp⟩

theorem mem_seg_right (a b : ℝ × ℝ) : mk b ∈ seg a b := ⟨1, by simp⟩

theorem isPreconnected_seg {a b : ℝ × ℝ} (h : a.2 ≠ b.2) : IsPreconnected (seg a b) := by
  refine isPreconnected_range ?_
  have hne : b.2 - a.2 ≠ 0 := fun h' => h (by linarith)
  refine continuous_mk_comp (fun s : unitInterval => a + (s : ℝ) • (b - a)) (by fun_prop) ?_
  intro s
  refine Filter.Eventually.of_forall fun t => ?_
  by_cases hts : t = s
  · exact Or.inl (by rw [hts])
  · right
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, ne_eq, add_right_inj]
    intro h'
    have : (t : ℝ) * (b.2 - a.2) = s * (b.2 - a.2) := h'
    exact hts (Subtype.ext (mul_right_cancel₀ hne this))

/-- If `p` lies on the segment from `a` to `m = (t, H)`, then `t` is determined by `a` and `p`. -/
theorem seg_avoid {a p : ℝ × ℝ} (hap : a ≠ p) (H t t' : ℝ) (hH : a.2 ≠ H)
    (h : mk p ∈ seg a (t, H)) (h' : mk p ∈ seg a (t', H)) : t = t' := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨s', hs'⟩ := h'
  have e := congrArg pt hs
  have e' := congrArg pt hs'
  simp only [pt_mk, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at e e'
  obtain ⟨e1, e2⟩ := e
  obtain ⟨e1', e2'⟩ := e'
  have hH' : H - a.2 ≠ 0 := fun h => hH (by linarith)
  have hss : (s : ℝ) = s' := by
    apply mul_right_cancel₀ hH'
    linarith
  have hs0 : (s : ℝ) ≠ 0 := by
    intro h0
    apply hap
    ext
    · rw [h0] at e1; linarith
    · rw [h0] at e2; linarith
  rw [← hss] at e1'
  apply mul_left_cancel₀ hs0
  linarith

/-- S000068 has P000204 false. -/
@[pibase_trait]
theorem not_hasCutPoint : ¬HasCutPoint DeletedDiameter := by
  intro h
  obtain ⟨x0, hx0⟩ := h.exists_cutPoint
  apply hx0
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  have hx' : x ≠ x0 := hx
  have hy' : y ≠ x0 := hy
  set p := pt x0
  set Hh : ℝ := |(pt x).2| + |(pt y).2| + 1 with hHh
  have h1 : (pt x).2 ≠ Hh := by
    intro h
    have := abs_nonneg (pt y).2
    linarith [le_abs_self (pt x).2]
  have h2 : (pt y).2 ≠ Hh := by
    intro h; have := abs_nonneg (pt x).2; linarith [le_abs_self (pt y).2]
  have hA : {t : ℝ | mk p ∈ seg (pt x) (t, Hh)}.Subsingleton := fun t ht t' ht' =>
    seg_avoid (fun h => hx' (pt_injective h)) Hh t t' h1 ht ht'
  have hB : {t : ℝ | mk p ∈ seg (pt y) (t, Hh)}.Subsingleton := fun t ht t' ht' =>
    seg_avoid (fun h => hy' (pt_injective h)) Hh t t' h2 ht ht'
  obtain ⟨t, ht⟩ := ((hA.finite.union hB.finite).infinite_compl).nonempty
  simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or] at ht
  refine ⟨seg (pt x) (t, Hh) ∪ seg (pt y) (t, Hh), ?_, Or.inl (mem_seg_left _ _),
    Or.inr (mem_seg_left _ _), IsPreconnected.union (mk (t, Hh)) (mem_seg_right _ _)
    (mem_seg_right _ _) (isPreconnected_seg h1) (isPreconnected_seg h2)⟩
  rintro z (hz | hz) hzx
  · exact ht.1 (by rwa [mem_singleton_iff.1 hzx] at hz)
  · exact ht.2 (by rwa [mem_singleton_iff.1 hzx] at hz)


/-- A set containing, around each of its points, a punctured disc is open. -/
theorem isOpen_of_punct {s : Set (ℝ × ℝ)}
    (h : ∀ p ∈ s, ∃ ε > 0, ∀ q, d2 p q < ε ^ 2 → ¬ (q.2 = p.2 ∧ q.1 ≠ p.1) → q ∈ s) :
    IsOpen (pt ⁻¹' s : Set DeletedDiameter) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨ε, hε, H⟩ := h _ hx
  exact ⟨pt ⁻¹' disc (pt x).1 (pt x).2 ε, fun y hy => H _ hy.1 hy.2, isOpen_disc hε,
    ⟨by simpa using pow_pos hε 2, by simp⟩⟩

/-- S000068 has P000082 false. -/
@[pibase_trait]
theorem not_locallyMetrizableSpace : ¬LocallyMetrizableSpace DeletedDiameter := by
  intro H
  obtain ⟨U, hU, hmet⟩ := H.exists_nhds (mk (0, 0))
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
  obtain ⟨ε, hε, hH⟩ := exists_punct' (s := pt '' V) (by rwa [pt_injective.preimage_image])
    ⟨_, hxV, rfl⟩
  set Dd : Set DeletedDiameter := pt ⁻¹' disc 0 0 ε with hDd
  have hDU : Dd ⊆ U := fun y hy => by
    obtain ⟨z, hz, hzy⟩ := hH (pt y) (by simpa [d2] using hy.1) (by simpa using hy.2)
    rw [← pt_injective hzy]; exact hVU hz
  have hDo : IsOpen Dd := isOpen_disc hε
  haveI : MetrizableSpace Dd :=
    (Topology.IsEmbedding.inclusion hDU).metrizableSpace
  have memD : ∀ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 < ε ^ 2 → q.2 ≠ 0 → mk q ∈ Dd :=
    fun q h1 h2 => ⟨by simpa using h1, fun h => h2 h.1⟩
  have hyD : mk (0, ε / 2) ∈ Dd := by
    exact memD _ (by simp; nlinarith) (by simp; positivity)
  let y : Dd := ⟨mk (0, ε / 2), hyD⟩
  let F : Set Dd := {w | (pt w.1).2 = ε / 2 ∧ (pt w.1).1 ≠ 0}
  have hF : IsClosed F := by
    rw [← isOpen_compl_iff]
    have : IsOpen (pt ⁻¹' {q : ℝ × ℝ | ¬ (q.2 = ε / 2 ∧ q.1 ≠ 0)} : Set DeletedDiameter) := by
      apply isOpen_of_punct
      intro p hp
      by_cases h : p.2 = ε / 2
      · refine ⟨1, one_pos, fun q _ hq => ?_⟩
        have : p.1 = 0 := by by_contra h'; exact hp ⟨h, h'⟩
        rintro ⟨h1, h2⟩
        exact hq ⟨by rw [h1, h], by rw [this]; exact h2⟩
      · refine ⟨|p.2 - ε / 2|, abs_pos.2 (sub_ne_zero.2 h), fun q hq _ => ?_⟩
        rintro ⟨h1, -⟩
        unfold d2 at hq
        have : |q.2 - p.2| < |p.2 - ε / 2| :=
          abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (q.1 - p.1)]) (abs_nonneg _)
        rw [h1, abs_sub_comm] at this
        exact lt_irrefl _ this
    exact this.preimage continuous_subtype_val
  have hyF : y ∉ F := fun h => h.2 rfl
  have hreg := RegularSpace.regular hF hyF
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.disjoint_iff.1 hreg
  obtain ⟨u, hu, htu⟩ := (mem_nhds_subtype _ _ _).1 ht
  obtain ⟨Vt, hVt, hVto, hyVt⟩ := mem_nhds_iff.1 hu
  obtain ⟨ε₁, hε₁, H₁⟩ := exists_punct' (s := pt '' Vt) (by rwa [pt_injective.preimage_image])
    ⟨_, hyVt, rfl⟩
  set δ : ℝ := min ε₁ ε / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ ε₁ / 4 := by rw [hδ]; gcongr; exact min_le_left _ _
  have hδ2 : δ ≤ ε / 4 := by rw [hδ]; gcongr; exact min_le_right _ _
  have hzD : mk (δ, ε / 2) ∈ Dd := by
    exact memD _ (by simp; nlinarith) (by simp; positivity)
  let z : Dd := ⟨mk (δ, ε / 2), hzD⟩
  have hzF : z ∈ F := ⟨rfl, by simpa using hδ0.ne'⟩
  obtain ⟨u', hu', hsu⟩ := (mem_nhds_subtype _ _ _).1 (mem_nhdsSet_iff_forall.1 hs z hzF)
  obtain ⟨Vs, hVs, hVso, hzVs⟩ := mem_nhds_iff.1 hu'
  obtain ⟨ε₂, hε₂, H₂⟩ := exists_punct' (s := pt '' Vs) (by rwa [pt_injective.preimage_image])
    ⟨_, hzVs, rfl⟩
  set η : ℝ := min (min ε₂ ε₁) ε / 4 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ ε₂ / 4 := by rw [hη]; gcongr; exact (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ ε₁ / 4 := by rw [hη]; gcongr; exact (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ ε / 4 := by rw [hη]; gcongr; exact min_le_right _ _
  have hmD : mk (δ, ε / 2 + η) ∈ Dd := by
    exact memD _ (by simp; nlinarith) (by simp; positivity)
  obtain ⟨m1, hm1, hm1'⟩ := H₁ (δ, ε / 2 + η) (by
    simp only [d2, pt_mk, y, z]; nlinarith) (by simp [y, z] <;> (intro h; linarith))
  obtain ⟨m2, hm2, hm2'⟩ := H₂ (δ, ε / 2 + η) (by
    simp only [d2, pt_mk, y, z]; nlinarith) (by simp [y, z] <;> (intro h; linarith))
  have e1 : m1 = mk (δ, ε / 2 + η) := pt_injective hm1'
  have e2 : m2 = mk (δ, ε / 2 + η) := pt_injective hm2'
  have hin_t : (⟨mk (δ, ε / 2 + η), hmD⟩ : Dd) ∈ t :=
    htu (hVt (show mk (δ, ε / 2 + η) ∈ Vt from e1 ▸ hm1))
  have hin_s : (⟨mk (δ, ε / 2 + η), hmD⟩ : Dd) ∈ s :=
    hsu (hVs (show mk (δ, ε / 2 + η) ∈ Vs from e2 ▸ hm2))
  exact Set.disjoint_left.1 hst hin_s hin_t


/-- Data of an injective path in the plane, continuous for the deleted diameter topology. -/
structure GoodPath (a b : ℝ × ℝ) (U : Set (ℝ × ℝ)) : Prop where
  exists_g : ∃ g : unitInterval → ℝ × ℝ, Continuous g ∧ Function.Injective g ∧
    (∀ s, ∀ᶠ t in 𝓝 s, g t = g s ∨ (g t).2 ≠ (g s).2) ∧ g 0 = a ∧ g 1 = b ∧ ∀ t, g t ∈ U

theorem ipc_sub (U : Set (ℝ × ℝ))
    (H : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → GoodPath a b U) :
    InjectivelyPathConnectedSpace (pt ⁻¹' U : Set DeletedDiameter) := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨g, hg, hinj, hcond, h0, h1, hU⟩ :=
    (H (pt x.1) x.2 (pt y.1) y.2 (fun h => hxy (Subtype.ext (pt_injective h)))).exists_g
  have hmem : ∀ t, mk (g t) ∈ (pt ⁻¹' U : Set DeletedDiameter) := fun t => hU t
  refine ⟨⟨⟨fun t => ⟨mk (g t), hmem t⟩, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact (continuous_mk_comp g hg hcond).subtype_mk _
  · exact Subtype.ext (by simp only; rw [h0])
  · exact Subtype.ext (by simp only; rw [h1])
  · intro s t hst
    exact hinj (congrArg (fun z : (pt ⁻¹' U : Set DeletedDiameter) => pt z.1) hst)

theorem goodPath_seg {a b : ℝ × ℝ} (h : a.2 ≠ b.2) {U : Set (ℝ × ℝ)}
    (hU : ∀ t : unitInterval, a + (t : ℝ) • (b - a) ∈ U) : GoodPath a b U := by
  have hne : b.2 - a.2 ≠ 0 := fun h' => h (by linarith)
  have hinj : ∀ s t : unitInterval, (a + (s : ℝ) • (b - a)).2 = (a + (t : ℝ) • (b - a)).2 →
      s = t := by
    intro s t hst
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, add_right_inj] at hst
    exact Subtype.ext (mul_right_cancel₀ hne hst)
  refine ⟨fun t : unitInterval => a + (t : ℝ) • (b - a), by fun_prop, fun s t hst => hinj s t
    (congrArg Prod.snd hst), fun s => Filter.Eventually.of_forall fun t => ?_, by simp, by simp,
    hU⟩
  by_cases hts : t = s
  · exact Or.inl (by rw [hts])
  · exact Or.inr fun h' => hts (hinj _ _ h')


theorem goodPath_tent {a b : ℝ × ℝ} (h2 : a.2 = b.2) (h1 : a.1 ≠ b.1) {c : ℝ} (hc : c ≠ 0)
    {U : Set (ℝ × ℝ)}
    (hU : ∀ t : unitInterval, (a.1 + (t : ℝ) * (b.1 - a.1),
      a.2 + c * (1 - |1 - 2 * (t : ℝ)|)) ∈ U) : GoodPath a b U := by
  let g : unitInterval → ℝ × ℝ := fun t =>
    (a.1 + (t : ℝ) * (b.1 - a.1), a.2 + c * (1 - |1 - 2 * (t : ℝ)|))
  have hg : Continuous g := by fun_prop
  have hinj : Function.Injective g := by
    intro s t hst
    have := congrArg Prod.fst hst
    simp only [g] at this
    have h3 : (s : ℝ) * (b.1 - a.1) = t * (b.1 - a.1) := by linarith
    exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 h1.symm) h3)
  refine ⟨g, hg, hinj, fun s => ?_, ?_, ?_, hU⟩
  · filter_upwards [tent_cond s] with t ht
    rcases ht with ht | ht
    · exact Or.inl (by rw [ht])
    · right
      intro h
      apply ht
      simp only [g] at h
      have : c * (|1 - 2 * (t : ℝ)| - |1 - 2 * (s : ℝ)|) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' hc
      · linarith
  · ext <;> simp [g, h2]
  · ext <;> norm_num [g, h2]

theorem goodPath_via {a p b : ℝ × ℝ}
    (hab : (a.2 < p.2 ∧ p.2 < b.2) ∨ (b.2 < p.2 ∧ p.2 < a.2)) {U : Set (ℝ × ℝ)}
    (hU : ∀ t : unitInterval, (if (t : ℝ) ≤ 1 / 2 then a + (2 * (t : ℝ)) • (p - a)
      else p + (2 * (t : ℝ) - 1) • (b - p)) ∈ U) : GoodPath a b U := by
  let g : unitInterval → ℝ × ℝ := fun t => if (t : ℝ) ≤ 1 / 2 then a + (2 * (t : ℝ)) • (p - a)
      else p + (2 * (t : ℝ) - 1) • (b - p)
  have hg : Continuous g := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtype_val continuous_const
      (fun t ht => ?_)
    rw [ht]; ext <;> simp <;> ring
  have hinj : ∀ s t, (g s).2 = (g t).2 → s = t := by
    intro s t hst
    simp only [g] at hst
    have hA : p.2 - a.2 ≠ 0 := by rcases hab with h | h <;> intro h' <;> linarith [h.1, h.2]
    have hB : b.2 - p.2 ≠ 0 := by rcases hab with h | h <;> intro h' <;> linarith [h.1, h.2]
    have s0 := s.2.1
    have s1 := s.2.2
    have t0 := t.2.1
    have t1 := t.2.2
    by_cases hs : (s : ℝ) ≤ 1 / 2 <;> by_cases ht : (t : ℝ) ≤ 1 / 2 <;> simp only [hs, ht, ite_true,
      ite_false, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul] at hst
    · have : (s : ℝ) * (p.2 - a.2) = t * (p.2 - a.2) := by linarith
      exact Subtype.ext (mul_right_cancel₀ hA this)
    · exfalso
      rcases hab with h | h <;> nlinarith [h.1, h.2, not_le.1 ht]
    · exfalso
      rcases hab with h | h <;> nlinarith [h.1, h.2, not_le.1 hs]
    · have : (s : ℝ) * (b.2 - p.2) = t * (b.2 - p.2) := by linarith
      exact Subtype.ext (mul_right_cancel₀ hB this)
  refine ⟨g, hg, fun s t hst => hinj s t (congrArg Prod.snd hst), fun s =>
    Filter.Eventually.of_forall fun t => ?_, ?_, ?_, hU⟩
  · by_cases h : t = s
    · exact Or.inl (by rw [h])
    · exact Or.inr fun h' => h (hinj _ _ h')
  · simp [g]
  · simp only [g, Set.Icc.coe_one]; norm_num


theorem d2_conv {p a b : ℝ × ℝ} {ε t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : d2 p a < ε ^ 2)
    (hb : d2 p b < ε ^ 2) : d2 p (a + t • (b - a)) < ε ^ 2 := by
  unfold d2 at *
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]
  have hpos : 0 < (1 - t) * (ε ^ 2 - ((a.1 - p.1) ^ 2 + (a.2 - p.2) ^ 2)) +
      t * (ε ^ 2 - ((b.1 - p.1) ^ 2 + (b.2 - p.2) ^ 2)) := by
    rcases eq_or_lt_of_le ht1 with h | h
    · rw [h]; nlinarith
    · have := mul_pos (sub_pos.2 h) (sub_pos.2 ha)
      have := mul_nonneg ht0 (sub_nonneg.2 hb.le)
      linarith
  nlinarith [mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1)) (sq_nonneg (a.1 - b.1)),
    mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1)) (sq_nonneg (a.2 - b.2))]

theorem seg_avoid_line {p a b : ℝ × ℝ} (ha : a.2 = p.2 → a.1 = p.1) (hb : b.2 = p.2 → b.1 = p.1)
    (hweak : (p.2 ≤ a.2 ∧ p.2 ≤ b.2) ∨ (a.2 ≤ p.2 ∧ b.2 ≤ p.2)) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : ¬ ((a + t • (b - a)).2 = p.2 ∧ (a + t • (b - a)).1 ≠ p.1) := by
  rintro ⟨h2, h1⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul] at h1 h2
  apply h1
  rcases eq_or_lt_of_le ht0 with h0 | h0
  · rw [← h0] at h2 ⊢
    simp only [zero_mul, add_zero] at h2 ⊢
    exact ha h2
  rcases eq_or_lt_of_le ht1 with h1' | h1'
  · rw [h1'] at h2 ⊢
    simp only [one_mul] at h2 ⊢
    have : b.2 = p.2 := by linarith
    have := hb this
    linarith
  have e1 : (1 - t) * (a.2 - p.2) + t * (b.2 - p.2) = 0 := by linarith
  have key : a.2 = p.2 ∧ b.2 = p.2 := by
    rcases hweak with ⟨w1, w2⟩ | ⟨w1, w2⟩
    · have n1 : 0 ≤ (1 - t) * (a.2 - p.2) := mul_nonneg (by linarith) (by linarith)
      have n2 : 0 ≤ t * (b.2 - p.2) := mul_nonneg ht0 (by linarith)
      have z1 : (1 - t) * (a.2 - p.2) = 0 := by linarith
      have z2 : t * (b.2 - p.2) = 0 := by linarith
      constructor
      · rcases mul_eq_zero.1 z1 with h | h <;> [linarith; linarith]
      · rcases mul_eq_zero.1 z2 with h | h <;> [linarith; linarith]
    · have n1 : (1 - t) * (a.2 - p.2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have n2 : t * (b.2 - p.2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 (by linarith)
      have z1 : (1 - t) * (a.2 - p.2) = 0 := by linarith
      have z2 : t * (b.2 - p.2) = 0 := by linarith
      constructor
      · rcases mul_eq_zero.1 z1 with h | h <;> [linarith; linarith]
      · rcases mul_eq_zero.1 z2 with h | h <;> [linarith; linarith]
  have := ha key.1
  have := hb key.2
  rw [‹a.1 = p.1›, ‹b.1 = p.1›]; ring


theorem d2_self (p : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) : d2 p p < ε ^ 2 := by
  simp [d2]; positivity

theorem ipc_disc (pc : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    InjectivelyPathConnectedSpace (pt ⁻¹' disc pc.1 pc.2 ε : Set DeletedDiameter) := by
  apply ipc_sub
  intro a ha b hb hab
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have ha' : a.2 = pc.2 → a.1 = pc.1 := fun h => by by_contra h'; exact ha2 ⟨h, h'⟩
  have hb' : b.2 = pc.2 → b.1 = pc.1 := fun h => by by_contra h'; exact hb2 ⟨h, h'⟩
  have hA : d2 pc a < ε ^ 2 := ha1
  have hB : d2 pc b < ε ^ 2 := hb1
  by_cases hh : a.2 = b.2
  · -- tent
    have hap : a.2 ≠ pc.2 := fun h => hab (by
      have := ha' h
      have := hb' (hh ▸ h)
      ext <;> simp_all)
    have hx : a.1 ≠ b.1 := fun h => hab (Prod.ext h hh)
    have hopen : IsOpen {q : ℝ × ℝ | d2 pc q < ε ^ 2} :=
      isOpen_lt (by unfold d2; fun_prop) continuous_const
    have hm0 : (((a.1 + b.1) / 2 : ℝ), a.2) ∈ {q : ℝ × ℝ | d2 pc q < ε ^ 2} := by
      have := d2_conv (p := pc) (t := 1 / 2) (by norm_num) (by norm_num) hA hB
      have e : a + (1 / 2 : ℝ) • (b - a) = (((a.1 + b.1) / 2 : ℝ), a.2) := by
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]; rw [← hh]; ring
      rw [mem_ofPred_eq]
      rw [← e]; exact this
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 hopen _ hm0
    set σ : ℝ := if pc.2 < a.2 then 1 else -1 with hσ
    set c : ℝ := σ * (r / 2) with hc
    have hσ1 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
    have hcr : |c| < r := by
      rw [hc, abs_mul, hσ1, one_mul, abs_of_pos (by positivity)]; linarith
    have hc0 : c ≠ 0 := by
      rw [hc, hσ]; split_ifs <;> positivity
    set m : ℝ × ℝ := (((a.1 + b.1) / 2 : ℝ), a.2 + c) with hmdef
    have hm : d2 pc m < ε ^ 2 := by
      have : m ∈ {q : ℝ × ℝ | d2 pc q < ε ^ 2} := by
        apply hrsub
        apply sup_ball_sub
        · simp [hmdef, hr]
        · simp only [hmdef, add_sub_cancel_left]; exact hcr
      exact this
    -- the sign of the height
    have hside : ∀ φ : ℝ, 0 ≤ φ → φ ≤ 1 → (pc.2 < a.2 → pc.2 < a.2 + c * φ) ∧
        (a.2 < pc.2 → a.2 + c * φ < pc.2) := by
      intro φ h0 h1
      constructor
      · intro h
        have : σ = 1 := by rw [hσ]; simp [h]
        rw [hc, this]; nlinarith
      · intro h
        have : σ = -1 := by rw [hσ]; simp [not_lt.2 h.le]
        rw [hc, this]; nlinarith
    refine goodPath_tent hh hx hc0 (fun t => ?_)
    have ht0 := t.2.1
    have ht1 := t.2.2
    have hφ0 : 0 ≤ 1 - |1 - 2 * (t : ℝ)| := by
      rw [sub_nonneg, abs_le]; constructor <;> linarith
    have hφ1 : 1 - |1 - 2 * (t : ℝ)| ≤ 1 := by simp
    refine ⟨?_, ?_⟩
    · show d2 pc _ < ε ^ 2
      by_cases hle : (t : ℝ) ≤ 1 / 2
      · have := d2_conv (p := pc) (t := 2 * t) (by linarith) (by linarith) hA hm
        convert this using 2
        rw [abs_of_nonneg (by linarith)]
        ext <;> simp <;> ring
      · have := d2_conv (p := pc) (t := 2 * t - 1) (by linarith) (by linarith) hm hB
        convert this using 2
        rw [abs_of_nonpos (by linarith)]
        ext <;> simp <;> [ring; (rw [← hh]; ring)]
    · rintro ⟨h1, -⟩
      simp only at h1
      rcases lt_or_gt_of_ne hap with h | h
      · have := (hside _ hφ0 hφ1).2 h
        linarith
      · have := (hside _ hφ0 hφ1).1 h
        linarith
  · by_cases hopp : (a.2 < pc.2 ∧ pc.2 < b.2) ∨ (b.2 < pc.2 ∧ pc.2 < a.2)
    · refine goodPath_via hopp (fun t => ?_)
      have ht0 := t.2.1
      have ht1 := t.2.2
      have hP : pc.2 = pc.2 → pc.1 = pc.1 := fun _ => rfl
      by_cases hle : (t : ℝ) ≤ 1 / 2
      · simp only [hle, ite_true]
        refine ⟨d2_conv (by linarith) (by linarith) hA (d2_self pc hε), ?_⟩
        refine seg_avoid_line ha' hP ?_ (by linarith) (by linarith)
        rcases hopp with h | h
        · right; exact ⟨h.1.le, le_rfl⟩
        · left; exact ⟨h.2.le, le_rfl⟩
      · simp only [hle, ite_false]
        refine ⟨d2_conv (by linarith) (by linarith) (d2_self pc hε) hB, ?_⟩
        refine seg_avoid_line hP hb' ?_ (by linarith) (by linarith)
        rcases hopp with h | h
        · left; exact ⟨le_rfl, h.2.le⟩
        · right; exact ⟨le_rfl, h.1.le⟩
    · have hweak : (pc.2 ≤ a.2 ∧ pc.2 ≤ b.2) ∨ (a.2 ≤ pc.2 ∧ b.2 ≤ pc.2) := by
        rcases le_total pc.2 a.2 with h1 | h1 <;> rcases le_total pc.2 b.2 with h2 | h2
        · exact Or.inl ⟨h1, h2⟩
        · rcases eq_or_lt_of_le h1 with h | h
          · exact Or.inr ⟨h.ge, h2⟩
          · rcases eq_or_lt_of_le h2 with h' | h'
            · exact Or.inl ⟨h1, h'.ge⟩
            · exact absurd (Or.inr ⟨h', h⟩) hopp
        · rcases eq_or_lt_of_le h2 with h | h
          · exact Or.inr ⟨h1, h.ge⟩
          · rcases eq_or_lt_of_le h1 with h' | h'
            · exact Or.inl ⟨h'.ge, h2⟩
            · exact absurd (Or.inl ⟨h', h⟩) hopp
        · exact Or.inr ⟨h1, h2⟩
      refine goodPath_seg hh (fun t => ⟨d2_conv t.2.1 t.2.2 hA hB, ?_⟩)
      exact seg_avoid_line ha' hb' hweak t.2.1 t.2.2


/-- S000068 has P000043. -/
@[pibase_trait]
theorem locallyInjectivelyPathConnectedSpace :
    LocallyInjectivelyPathConnectedSpace DeletedDiameter := by
  refine ⟨isTopologicalBasis_of_isOpen_of_nhds (fun u hu => hu.1) fun a u hau hu => ?_⟩
  obtain ⟨ε, hε, H⟩ := exists_punct' (s := pt '' u) (by rwa [pt_injective.preimage_image])
    ⟨a, hau, rfl⟩
  refine ⟨pt ⁻¹' disc (pt a).1 (pt a).2 ε, ⟨isOpen_disc hε, ipc_disc (pt a) hε⟩,
    ⟨by simpa [d2] using pow_pos hε 2, by simp⟩, fun y hy => ?_⟩
  obtain ⟨z, hz, hzy⟩ := H (pt y) hy.1 (by simpa [d2] using hy.2)
  rwa [← pt_injective hzy]

end PiBase.DeletedDiameter

