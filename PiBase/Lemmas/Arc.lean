module

public import Mathlib

/-!
# Arcs from paths

We prove that in a Hausdorff space, every path between two distinct points contains an arc
(a path that is an embedding) between them, see `PiBase.exists_arc_of_path`.

The proof follows the "loop deletion" idea of J. Brazas, *Constructing arcs from paths using
Zorn's lemma*, in the dual form of R. Börger: by Zorn's lemma there is a minimal closed set
`C ⊆ [0, 1]` containing `0` and `1` such that `γ` takes equal values at the endpoints of every
bounded gap of `C`. Minimality shows that `γ s = γ t` for `s < t` in `C` iff `(s, t)` is a gap.
The collapsing function `[0, 1] → [0, 1]` is the cumulative distribution function of an atomless
probability measure supported by `C` which charges every open interval meeting `C ∩ (0, 1)`.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal

namespace PiBase

/-- A closed subset of `ℝ` containing a nonempty preperfect set is uncountable. -/
lemma not_countable_of_preperfect_subset {P S : Set ℝ} (hP : Preperfect P) (hne : P.Nonempty)
    (hS : IsClosed S) (hPS : P ⊆ S) : ¬ S.Countable := by
  have hU : Uncountable (ℕ → Bool) := by
    rw [← Cardinal.aleph0_lt_mk_iff]; simpa using Cardinal.aleph0_lt_continuum
  intro hc
  obtain ⟨f, hfP, -, hfi⟩ := hP.perfect_closure.exists_nat_bool_injection hne.closure
  have : (range f).Countable := hc.mono (hfP.trans (closure_minimal hPS hS))
  have : Countable (ℕ → Bool) := by
    have := this.to_subtype
    exact Function.Injective.countable (f := rangeFactorization f)
      (fun x y h ↦ hfi (congrArg Subtype.val h))
  exact Uncountable.not_countable this

/-- An uncountable closed subset of `ℝ` carries an atomless probability measure. -/
lemma exists_measure_of_not_countable {S : Set ℝ} (hS : IsClosed S) (hc : ¬ S.Countable) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ x, μ {x} = 0) ∧ μ Sᶜ = 0 := by
  have := hS.polishSpace
  let e : S ≃ᵐ ℝ := PolishSpace.measurableEquivOfNotCountable
    (by rwa [← countable_coe_iff] at hc) Uncountable.not_countable
  let F : ℝ → ℝ := Subtype.val ∘ e.symm
  have hF : Measurable F := measurable_subtypeVal.comp e.symm.measurable
  have hFi : Function.Injective F := Subtype.val_injective.comp e.symm.injective
  refine ⟨(volume.restrict (Icc (0 : ℝ) 1)).map F, ?_, fun x ↦ ?_, ?_⟩
  · constructor
    rw [Measure.map_apply hF MeasurableSet.univ]
    simp
  · rw [Measure.map_apply hF (measurableSet_singleton x)]
    have hsub : (F ⁻¹' {x}).Subsingleton := fun y hy z hz ↦ hFi (hy.trans hz.symm)
    rcases hsub.eq_empty_or_singleton with h | ⟨y, h⟩
    · simp [h]
    · rw [h]
      exact le_antisymm ((Measure.le_iff'.1 Measure.restrict_le_self {y}).trans (by simp))
        bot_le
  · rw [Measure.map_apply hF hS.isOpen_compl.measurableSet]
    have : F ⁻¹' Sᶜ = ∅ := by
      ext y
      simp [F]
    simp [this]

/-- Let `P ⊆ C ⊆ ℝ`, where `C` is closed and `P` is nonempty and preperfect. Then there is an
atomless probability measure supported by `C` that charges every open interval meeting `P`. -/
lemma exists_measure_of_preperfect {C P : Set ℝ} (hC : IsClosed C) (hP : Preperfect P)
    (hPC : P ⊆ C) (hne : P.Nonempty) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ (∀ x, ν {x} = 0) ∧ ν Cᶜ = 0 ∧
      ∀ a b, (Ioo a b ∩ P).Nonempty → 0 < ν (Ioo a b) := by
  have key : ∀ q : ℚ × ℚ, ∃ μ : Measure ℝ, μ univ ≤ 1 ∧ (∀ x, μ {x} = 0) ∧ μ Cᶜ = 0 ∧
      ((Ioo (q.1 : ℝ) q.2 ∩ P).Nonempty → μ (Icc (q.1 : ℝ) q.2) = 1) := by
    intro q
    by_cases hq : (Ioo (q.1 : ℝ) q.2 ∩ P).Nonempty
    · have hS : IsClosed (C ∩ Icc (q.1 : ℝ) q.2) := hC.inter isClosed_Icc
      obtain ⟨μ, hμ, hμ0, hμS⟩ := exists_measure_of_not_countable hS
        (not_countable_of_preperfect_subset (hP.open_inter isOpen_Ioo) hq hS
          (fun x hx ↦ ⟨hPC hx.2, Ioo_subset_Icc_self hx.1⟩))
      refine ⟨μ, prob_le_one, hμ0,
        measure_mono_null (compl_subset_compl.2 inter_subset_left) hμS, fun _ ↦ ?_⟩
      exact (prob_compl_eq_zero_iff measurableSet_Icc).1
        (measure_mono_null (compl_subset_compl.2 inter_subset_right) hμS)
    · exact ⟨0, by simp, by simp, by simp, fun h ↦ (hq h).elim⟩
  choose μ hμ1 hμ0 hμC hμI using key
  set w : ℚ × ℚ → ℝ≥0∞ := fun q ↦ (1 / 2) ^ Encodable.encode q with hw
  set ν' : Measure ℝ := Measure.sum fun q ↦ w q • μ q with hν'
  have hν'apply : ∀ s, MeasurableSet s → ν' s = ∑' q, w q * μ q s := fun s hs ↦ by
    simp [ν', Measure.sum_apply _ hs]
  have hfin : ν' univ ≠ ∞ := by
    rw [hν'apply _ MeasurableSet.univ]
    refine ne_top_of_le_ne_top (b := ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ n) ?_ ?_
    · rw [ENNReal.tsum_geometric]
      simp
    · calc ∑' q, w q * μ q univ ≤ ∑' q, w q :=
            tsum_le_tsum fun q ↦ mul_le_of_le_one_right' (hμ1 q)
        _ ≤ _ := tsum_comp_le_tsum_of_injective Encodable.encode_injective
            (fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ n)
  have hpos : ∀ a b, (Ioo a b ∩ P).Nonempty → 0 < ν' (Ioo a b) := by
    rintro a b ⟨p, ⟨hap, hpb⟩, hp⟩
    obtain ⟨q₁, haq, hqp⟩ := exists_rat_btwn hap
    obtain ⟨q₂, hpq, hqb⟩ := exists_rat_btwn hpb
    have h1 : μ (q₁, q₂) (Icc (q₁ : ℝ) q₂) = 1 := hμI (q₁, q₂) ⟨p, ⟨hqp, hpq⟩, hp⟩
    calc 0 < w (q₁, q₂) * μ (q₁, q₂) (Icc (q₁ : ℝ) q₂) := by
          simp only [h1, mul_one, w]; exact ENNReal.pow_pos (by norm_num) _
      _ ≤ w (q₁, q₂) * μ (q₁, q₂) (Ioo a b) := by
          gcongr
          exact Icc_subset_Ioo haq hqb
      _ ≤ ∑' q, w q * μ q (Ioo a b) := le_tsum ( fun q ↦ w q * μ q (Ioo a b)) _
      _ = ν' (Ioo a b) := (hν'apply _ measurableSet_Ioo).symm
  have hne' : ν' univ ≠ 0 := by
    obtain ⟨p, hp⟩ := hne
    exact pos_iff_ne_zero.1 ((hpos (p - 1) (p + 1)
      ⟨p, ⟨by linarith, by linarith⟩, hp⟩).trans_le (measure_mono (subset_univ _)))
  have : IsFiniteMeasure ν' := ⟨hfin.lt_top⟩
  have : NeZero ν' := ⟨fun h ↦ hne' (by simp [h])⟩
  refine ⟨(ν' univ)⁻¹ • ν', inferInstance, fun x ↦ ?_, ?_, fun a b h ↦ ?_⟩
  · simp [hν'apply _ (measurableSet_singleton x), hμ0]
  · simp [hν'apply _ hC.isOpen_compl.measurableSet, hμC]
  · simp only [smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 hfin) (hpos a b h).ne'

/-- **Minimal loop cancellation.** For a continuous map `g : ℝ → X` to a Hausdorff space, there
is a closed set `C ⊆ [0, 1]` containing `0` and `1` such that for `s < t` in `C`, we have
`g s = g t` if and only if `(s, t)` misses `C`. -/
lemma exists_minimal_closed_gap {X : Type*} [TopologicalSpace X] [T2Space X] {g : ℝ → X}
    (hg : Continuous g) :
    ∃ C : Set ℝ, IsClosed C ∧ C ⊆ Icc 0 1 ∧ 0 ∈ C ∧ 1 ∈ C ∧
      (∀ s ∈ C, ∀ t ∈ C, s < t → Ioo s t ∩ C = ∅ → g s = g t) ∧
      (∀ s ∈ C, ∀ t ∈ C, s < t → g s = g t → Ioo s t ∩ C = ∅) := by
  set F : Set (Set ℝ) := {C | IsClosed C ∧ C ⊆ Icc 0 1 ∧ 0 ∈ C ∧ 1 ∈ C ∧
      ∀ s ∈ C, ∀ t ∈ C, s < t → Ioo s t ∩ C = ∅ → g s = g t} with hF
  obtain ⟨C, hCF, hmin⟩ : ∃ C, Minimal (· ∈ F) C := by
    refine zorn_superset F fun c hcF hc ↦ ?_
    rcases c.eq_empty_or_nonempty with rfl | hne
    · refine ⟨Icc 0 1, ⟨isClosed_Icc, subset_rfl, by simp, by simp, ?_⟩, by simp⟩
      intro s hs t ht hst h
      exact absurd h (Nonempty.ne_empty ⟨(s + t) / 2, ⟨by linarith, by linarith⟩,
        by linarith [hs.1], by linarith [ht.2]⟩)
    refine ⟨⋂₀ c, ⟨isClosed_sInter fun C hC ↦ (hcF hC).1, ?_, ?_, ?_, ?_⟩,
      fun C hC ↦ sInter_subset_of_mem hC⟩
    · obtain ⟨C, hC⟩ := hne
      exact (sInter_subset_of_mem hC).trans (hcF hC).2.1
    · exact mem_sInter.2 fun C hC ↦ (hcF hC).2.2.1
    · exact mem_sInter.2 fun C hC ↦ (hcF hC).2.2.2.1
    intro s hs t ht hst hK
    by_contra hne'
    obtain ⟨u, v, hu, hv, hsu, htv, huv⟩ := t2_separation hne'
    obtain ⟨ε, hε, hεu⟩ :=
      Metric.mem_nhds_iff.1 (hg.continuousAt.preimage_mem_nhds (hu.mem_nhds hsu))
    obtain ⟨δ, hδ, hδv⟩ :=
      Metric.mem_nhds_iff.1 (hg.continuousAt.preimage_mem_nhds (hv.mem_nhds htv))
    set e := min (min ε δ) (t - s) / 3 with he
    have he0 : 0 < e := by
      have : 0 < t - s := by linarith
      positivity
    have h1 : min (min ε δ) (t - s) ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : min (min ε δ) (t - s) ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : min (min ε δ) (t - s) ≤ t - s := min_le_right _ _
    have heε : e < ε := by linarith
    have heδ : e < δ := by linarith
    have hest : 2 * e < t - s := by linarith
    have : Nonempty c := hne.to_subtype
    have hIK : Icc (s + e) (t - e) ∩ ⋂ C : c, (C : Set ℝ) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun x ⟨hx, hxK⟩ ↦ ?_
      refine (eq_empty_iff_forall_notMem.1 hK) x ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
      exact mem_sInter.2 fun C hC ↦ mem_iInter.1 hxK ⟨C, hC⟩
    have hdir : Directed (· ⊇ ·) (fun C : c ↦ (C : Set ℝ)) := by
      intro A B
      rcases hc.total A.2 B.2 with h | h
      · exact ⟨A, le_rfl, h⟩
      · exact ⟨B, h, le_rfl⟩
    obtain ⟨⟨C, hC⟩, hCe⟩ := (isCompact_Icc (a := s + e) (b := t - e)).elim_directed_family_closed
      (fun C : c ↦ (C : Set ℝ)) (fun C ↦ (hcF C.2).1) (disjoint_iff_inter_eq_empty.2 hIK) hdir
    obtain ⟨-, -, -, -, hgapC⟩ := hcF hC
    have hsC : s ∈ C := mem_sInter.1 hs C hC
    have htC : t ∈ C := mem_sInter.1 ht C hC
    have hCcpt : IsCompact C := isCompact_Icc.of_isClosed_subset (hcF hC).1 (hcF hC).2.1
    obtain ⟨a, ⟨haC, has, hase⟩, hamax⟩ := (hCcpt.inter_right isClosed_Icc).exists_isGreatest
      (⟨s, hsC, le_rfl, by linarith⟩ : (C ∩ Icc s (s + e)).Nonempty)
    obtain ⟨b, ⟨hbC, hteb, hbt⟩, hbmin⟩ := (hCcpt.inter_right isClosed_Icc).exists_isLeast
      (⟨t, htC, by linarith, le_rfl⟩ : (C ∩ Icc (t - e) t).Nonempty)
    have hgap : Ioo a b ∩ C = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun x ⟨⟨hax, hxb⟩, hxC⟩ ↦ ?_
      by_cases hx1 : x ≤ s + e
      · exact hax.not_ge (hamax ⟨hxC, by linarith, hx1⟩)
      by_cases hx2 : t - e ≤ x
      · exact hxb.not_ge (hbmin ⟨hxC, hx2, by linarith⟩)
      exact disjoint_left.1 hCe ⟨by linarith, by linarith⟩ hxC
    have hgab := hgapC a haC b hbC (by linarith) hgap
    have ha : a ∈ Metric.ball s ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    have hb : b ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    exact huv.ne_of_mem (hεu ha) (hδv hb) hgab
  obtain ⟨hCc, hC01, h0, h1, hgap⟩ := hCF
  refine ⟨C, hCc, hC01, h0, h1, hgap, fun s hs t ht hst hgst ↦ ?_⟩
  have hC' : C \ Ioo s t ∈ F := by
    refine ⟨hCc.sdiff isOpen_Ioo, sdiff_subset.trans hC01, ⟨h0, fun h ↦ ?_⟩, ⟨h1, fun h ↦ ?_⟩, ?_⟩
    · exact h.1.not_ge (hC01 hs).1
    · exact h.2.not_ge (hC01 ht).2
    intro u hu v hv huv hempty
    by_cases hC : Ioo u v ∩ C = ∅
    · exact hgap u hu.1 v hv.1 huv hC
    obtain ⟨w, hw, hwC⟩ := ne_empty_iff_nonempty.1 hC
    have hwst : w ∈ Ioo s t := by
      by_contra h
      exact (eq_empty_iff_forall_notMem.1 hempty) w ⟨hw, hwC, h⟩
    have hus : u ≤ s := by
      by_contra h
      push Not at h
      exact hu.2 ⟨h, hw.1.trans hwst.2⟩
    have htv : t ≤ v := by
      by_contra h
      push Not at h
      exact hv.2 ⟨hwst.1.trans hw.2, h⟩
    have hus' : u = s := by
      by_contra h
      exact (eq_empty_iff_forall_notMem.1 hempty) s
        ⟨⟨lt_of_le_of_ne hus h, hwst.1.trans hw.2⟩, hs, fun h' ↦ lt_irrefl s h'.1⟩
    have hvt : v = t := by
      by_contra h
      exact (eq_empty_iff_forall_notMem.1 hempty) t
        ⟨⟨hw.1.trans hwst.2, lt_of_le_of_ne htv (Ne.symm h)⟩, ht, fun h' ↦ lt_irrefl t h'.2⟩
    rw [hus', hvt]
    exact hgst
  have := hmin hC' sdiff_subset
  exact eq_empty_iff_forall_notMem.2 fun x ⟨hx, hxC⟩ ↦ (this hxC).2 hx

/-- In the setting of `exists_minimal_closed_gap`, the set `(0, 1) ∩ C` has no isolated
points. -/
lemma preperfect_Ioo_inter_of_minimal {X : Type*} {g : ℝ → X} {C : Set ℝ} (hCc : IsClosed C)
    (hC01 : C ⊆ Icc 0 1) (h0 : 0 ∈ C) (h1 : 1 ∈ C)
    (hgap : ∀ s ∈ C, ∀ t ∈ C, s < t → Ioo s t ∩ C = ∅ → g s = g t)
    (hmin : ∀ s ∈ C, ∀ t ∈ C, s < t → g s = g t → Ioo s t ∩ C = ∅) :
    Preperfect (Ioo 0 1 ∩ C) := by
  rintro x ⟨hx01, hxC⟩
  rw [accPt_iff_nhds]
  by_contra! H
  obtain ⟨U, hU, hUx⟩ := H
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  set r := min ε (min x (1 - x)) / 2 with hr
  have hr0 : 0 < r := by
    have : 0 < 1 - x := by linarith [hx01.2]
    have := hx01.1
    positivity
  have hm1 : min ε (min x (1 - x)) ≤ ε := min_le_left _ _
  have hm2 : min ε (min x (1 - x)) ≤ x := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : min ε (min x (1 - x)) ≤ 1 - x := (min_le_right _ _).trans (min_le_right _ _)
  have hiso : ∀ y ∈ C, x - r ≤ y → y ≤ x + r → y = x := by
    intro y hy h1 h2
    refine hUx y ⟨hεU ?_, ⟨by linarith, by linarith⟩, hy⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hCcpt : IsCompact C := isCompact_Icc.of_isClosed_subset hCc hC01
  obtain ⟨a, ⟨haC, ha⟩, hamax⟩ := (hCcpt.inter_right isClosed_Iic).exists_isGreatest
    (⟨0, h0, by simp; linarith⟩ : (C ∩ Iic (x - r)).Nonempty)
  obtain ⟨b, ⟨hbC, hb⟩, hbmin⟩ := (hCcpt.inter_right isClosed_Ici).exists_isLeast
    (⟨1, h1, by simp; linarith⟩ : (C ∩ Ici (x + r)).Nonempty)
  have ha' : a < x := by simp only [mem_Iic] at ha; linarith
  have hb' : x < b := by simp only [mem_Ici] at hb; linarith
  have hax : g a = g x := hgap a haC x hxC ha' <| eq_empty_iff_forall_notMem.2
    fun y ⟨⟨hay, hyx⟩, hyC⟩ ↦ by
      by_cases hy : y ≤ x - r
      · exact hay.not_ge (hamax ⟨hyC, hy⟩)
      · exact hyx.ne (hiso y hyC (by linarith) (by linarith))
  have hxb : g x = g b := hgap x hxC b hbC hb' <| eq_empty_iff_forall_notMem.2
    fun y ⟨⟨hxy, hyb⟩, hyC⟩ ↦ by
      by_cases hy : x + r ≤ y
      · exact hyb.not_ge (hbmin ⟨hyC, hy⟩)
      · exact hxy.ne' (hiso y hyC (by linarith) (by linarith))
  exact (eq_empty_iff_forall_notMem.1 (hmin a haC b hbC (ha'.trans hb') (hax.trans hxb)))
    x ⟨⟨ha', hb'⟩, hxC⟩

/-- In a Hausdorff space, a path between two distinct points contains an arc between them:
there is a path with the same endpoints that is an embedding and whose range is contained in
the range of the original path. -/
theorem exists_arc_of_path {X : Type*} [TopologicalSpace X] [T2Space X] {a b : X}
    (γ : Path a b) (hab : a ≠ b) : ∃ β : Path a b, IsEmbedding β ∧ range β ⊆ range γ := by
  set g : ℝ → X := ⇑γ.extend with hg_def
  have hg : Continuous g := γ.continuous_extend
  obtain ⟨C, hCc, hC01, h0, h1, hgap, hmin⟩ := exists_minimal_closed_gap hg
  set P := Ioo (0 : ℝ) 1 ∩ C with hP_def
  have hP : Preperfect P := preperfect_Ioo_inter_of_minimal hCc hC01 h0 h1 hgap hmin
  have hPne : P.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro h
    exact hab (by simpa [g] using hgap 0 h0 1 h1 one_pos h)
  obtain ⟨ν, hν, hν0, hνC, hνpos⟩ := exists_measure_of_preperfect hCc hP inter_subset_right hPne
  set φ := ProbabilityTheory.cdf ν with hφ_def
  have hIoc : ∀ s t, ν (Ioc s t) = ENNReal.ofReal (φ t - φ s) := fun s t ↦ by
    rw [← φ.measure_Ioc s t, hφ_def, ProbabilityTheory.measure_cdf]
  have hφc : Continuous φ := by
    refine continuous_iff_continuousAt.2 fun x ↦ continuousAt_iff_continuous_left'_right'.2
      ⟨?_, (φ.right_continuous x).mono Ioi_subset_Ici_self⟩
    rw [φ.mono.continuousWithinAt_Iio_iff_leftLim_eq]
    have := φ.measure_singleton x
    rw [hφ_def, ProbabilityTheory.measure_cdf, hν0, eq_comm, ENNReal.ofReal_eq_zero,
      sub_nonpos] at this
    exact le_antisymm (φ.mono.leftLim_le le_rfl) this
  have hnull : ∀ s, s ∩ C = ∅ → ν s = 0 := fun s hs ↦
    measure_mono_null (t := Cᶜ)
    (fun x hx hxC ↦ (eq_empty_iff_forall_notMem.1 hs) x ⟨hx, hxC⟩) hνC
  have hφeq : ∀ s t, s ≤ t → Ioo s t ∩ C = ∅ → φ s = φ t := by
    intro s t hst hC
    rcases hst.eq_or_lt with rfl | hst
    · rfl
    have : ν (Ioc s t) = 0 := by
      rw [← insert_right_Ioo hst, insert_eq]
      exact measure_union_null (hν0 t) (hnull _ hC)
    rw [hIoc, ENNReal.ofReal_eq_zero, sub_nonpos] at this
    exact le_antisymm (φ.mono hst.le) this
  have hφ0 : φ 0 = 0 := by
    rw [hφ_def, ProbabilityTheory.cdf_eq_real, measureReal_def, ← Iio_union_right,
      measure_union_null (hnull _ ?_) (hν0 0)]
    · simp
    · exact eq_empty_iff_forall_notMem.2 fun x ⟨hx, hxC⟩ ↦ (hC01 hxC).1.not_gt hx
  have hφ1 : φ 1 = 1 := by
    rw [hφ_def, ProbabilityTheory.cdf_eq_real, measureReal_def,
      (prob_compl_eq_zero_iff measurableSet_Iic).1, ENNReal.toReal_one]
    rw [compl_Iic]
    exact hnull _ (eq_empty_iff_forall_notMem.2 fun x ⟨hx, hxC⟩ ↦ (hC01 hxC).2.not_gt hx)
  have hlt : ∀ s ∈ C, ∀ t ∈ C, s < t → (φ s = φ t ↔ g s = g t) := by
    intro s hs t ht hst
    constructor
    · intro h
      refine hgap s hs t ht hst (eq_empty_iff_forall_notMem.2 fun p hp ↦ ?_)
      have hpos := hνpos s t ⟨p, hp.1, ⟨(hC01 hs).1.trans_lt hp.1.1,
        hp.1.2.trans_le (hC01 ht).2⟩, hp.2⟩
      have h2 : ν (Ioc s t) = 0 := by rw [hIoc, h, sub_self, ENNReal.ofReal_zero]
      exact hpos.ne' (measure_mono_null Ioo_subset_Ioc_self h2)
    · intro h
      exact hφeq s t hst.le (hmin s hs t ht hst h)
  have hiff : ∀ s ∈ C, ∀ t ∈ C, φ s = φ t ↔ g s = g t := by
    intro s hs t ht
    rcases lt_trichotomy s t with h | rfl | h
    · exact hlt s hs t ht h
    · simp
    · rw [eq_comm, @eq_comm _ (g s)]
      exact hlt t ht s hs h
  have hsurj : ∀ y ∈ Icc (0 : ℝ) 1, ∃ c ∈ C, φ c = y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ : y ∈ φ '' Icc 0 1 :=
      intermediate_value_Icc zero_le_one hφc.continuousOn (by rwa [hφ0, hφ1])
    have hCcpt : IsCompact C := isCompact_Icc.of_isClosed_subset hCc hC01
    obtain ⟨c, ⟨hcC, hcx⟩, hcmax⟩ := (hCcpt.inter_right isClosed_Iic).exists_isGreatest
      (⟨0, h0, hx.1⟩ : (C ∩ Iic x).Nonempty)
    refine ⟨c, hcC, hφeq c x hcx (eq_empty_iff_forall_notMem.2 fun z ⟨⟨hcz, hzx⟩, hzC⟩ ↦ ?_)⟩
    exact hcz.not_ge (hcmax ⟨hzC, hzx.le⟩)
  have hCcpt : IsCompact C := isCompact_Icc.of_isClosed_subset hCc hC01
  have : CompactSpace C := isCompact_iff_compactSpace.1 hCcpt
  let f : C → unitInterval := fun c ↦
    ⟨φ c, ProbabilityTheory.cdf_nonneg _ _, ProbabilityTheory.cdf_le_one _ _⟩
  have hf : Continuous f := (hφc.comp continuous_subtypeVal).subtype_mk _
  have hfs : Function.Surjective f := fun y ↦ by
    obtain ⟨c, hc, hcy⟩ := hsurj y y.2
    exact ⟨⟨c, hc⟩, Subtype.ext hcy⟩
  have hq := Topology.IsQuotientMap.of_surjective_continuous hfs hf
  choose c hc using hfs
  let β : unitInterval → X := fun y ↦ g (c y)
  have hβf : β ∘ f = g ∘ Subtype.val := funext fun x ↦
    (hiff _ (c (f x)).2 _ x.2).1 (congrArg Subtype.val (hc (f x)))
  have hβc : Continuous β := hq.continuous_iff.2 (hβf ▸ hg.comp continuous_subtypeVal)
  have hβi : Function.Injective β := fun y y' h ↦ by
    rw [← hc y, ← hc y']
    exact Subtype.ext ((hiff _ (c y).2 _ (c y').2).2 h)
  have hβ0 : β 0 = a := by
    have : φ (c 0) = φ 0 := by rw [hφ0]; exact congrArg Subtype.val (hc 0)
    change g (c 0) = a
    rw [(hiff _ (c 0).2 0 h0).1 this]
    exact γ.extend_zero
  have hβ1 : β 1 = b := by
    have : φ (c 1) = φ 1 := by rw [hφ1]; exact congrArg Subtype.val (hc 1)
    change g (c 1) = b
    rw [(hiff _ (c 1).2 1 h1).1 this]
    exact γ.extend_one
  refine ⟨⟨⟨β, hβc⟩, hβ0, hβ1⟩, (hβc.isClosedEmbedding hβi).isEmbedding, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact ⟨⟨c y, hC01 (c y).2⟩, (γ.extend_apply _).symm⟩

end PiBase
