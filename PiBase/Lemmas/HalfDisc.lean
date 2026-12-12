module

public import Mathlib
public import PiBase.Spaces.HalfDisc
public import PiBase.Lemmas.DeletedRadius
public import PiBase.Properties.InjectivelyPathConnectedSpace

/-!
# Auxiliary API for the half-disc topology (S000070)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.HalfDisc

/-- The generating family of `HalfDisc`. -/
abbrev gen : Set (Set HalfDisc.Carrier) :=
    ({S | ∃ V : Set (ℝ × ℝ), IsOpen V ∧ S = {p : HalfDisc.Carrier | 0 < p.val.2 ∧ p.val ∈ V}} ∪
      {S | ∃ (x : ℝ × ℝ) (V : Set (ℝ × ℝ)), IsOpen V ∧ x.2 = 0 ∧ x ∈ V ∧
        S = {p : HalfDisc.Carrier | p.val = x ∨ (0 < p.val.2 ∧ p.val ∈ V)}})

/-- The topology defining `HalfDisc`. -/
abbrev tH : TopologicalSpace HalfDisc.Carrier := generateFrom gen

/-- The point of the plane underlying a point of `HalfDisc`. -/
abbrev pt (x : HalfDisc) : ℝ × ℝ := (WithTopology.ofTopology x).1

/-- The point of `HalfDisc` with given underlying point of the carrier. -/
abbrev toH : HalfDisc.Carrier → HalfDisc := WithTopology.toTopology tH

/-- The basic neighbourhoods. -/
def Nb (p : ℝ × ℝ) (V : Set (ℝ × ℝ)) : Set HalfDisc.Carrier :=
  {q | (q.val = p ∧ p.2 = 0) ∨ (0 < q.val.2 ∧ q.val ∈ V)}

lemma Nb_mem_gen {p : ℝ × ℝ} {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hp : p.2 = 0 → p ∈ V) :
    Nb p V ∈ gen := by
  by_cases h : p.2 = 0
  · refine Or.inr ⟨p, V, hV, h, hp h, ?_⟩
    ext q
    simp [Nb, h]
  · refine Or.inl ⟨V, hV, ?_⟩
    ext q
    simp [Nb, h]

lemma isOpen_Nb {p : ℝ × ℝ} {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hp : p.2 = 0 → p ∈ V) :
    IsOpen[tH] (Nb p V) :=
  .basic _ (Nb_mem_gen hV hp)

lemma Nb_mono {p : ℝ × ℝ} {V W : Set (ℝ × ℝ)} (h : V ⊆ W) : Nb p V ⊆ Nb p W := by
  rintro q (h1 | ⟨h1, h2⟩)
  · exact Or.inl h1
  · exact Or.inr ⟨h1, h h2⟩

lemma mem_Nb_self {q : HalfDisc.Carrier} {V : Set (ℝ × ℝ)} (hV : q.val ∈ V) : q ∈ Nb q.val V := by
  rcases q.2.eq_or_lt with h | h
  · exact Or.inl ⟨rfl, h.symm⟩
  · exact Or.inr ⟨h, hV⟩

lemma exists_Nb_subset {q : HalfDisc.Carrier} {s : Set HalfDisc.Carrier} (hs : s ∈ gen)
    (hq : q ∈ s) : ∃ r > 0, Nb q.val (Metric.ball q.val r) ⊆ s := by
  rcases hs with ⟨V, hV, rfl⟩ | ⟨x, V, hV, hx0, hxV, rfl⟩
  · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hV q.val hq.2
    refine ⟨r, hr, ?_⟩
    rintro q' (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact absurd h2 hq.1.ne'
    · exact ⟨h1, hsub h2⟩
  · rcases hq with hq | ⟨hq1, hq2⟩
    · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hV q.val (hq ▸ hxV)
      refine ⟨r, hr, ?_⟩
      rintro q' (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl (h1.trans hq)
      · exact Or.inr ⟨h1, hsub h2⟩
    · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hV q.val hq2
      refine ⟨r, hr, ?_⟩
      rintro q' (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact absurd h2 hq1.ne'
      · exact Or.inr ⟨h1, hsub h2⟩

/-- The neighbourhood basis of `tH`. -/
lemma hasBasis_nhds (q : HalfDisc.Carrier) :
    (@nhds _ tH q).HasBasis (fun r : ℝ ↦ 0 < r) (fun r ↦ Nb q.val (Metric.ball q.val r)) := by
  let _ := tH
  rw [nhds_generateFrom]
  have hdir : DirectedOn (id ⁻¹'o (· ≥ ·)) {s | q ∈ s ∧ s ∈ gen} := by
    rintro x ⟨hxq, hx⟩ y ⟨hyq, hy⟩
    obtain ⟨r1, h1, hs1⟩ := exists_Nb_subset hx hxq
    obtain ⟨r2, h2, hs2⟩ := exists_Nb_subset hy hyq
    have hr : 0 < min r1 r2 := lt_min h1 h2
    have hmem : q.val ∈ Metric.ball q.val (min r1 r2) := Metric.mem_ball_self hr
    refine ⟨Nb q.val (Metric.ball q.val (min r1 r2)), ⟨mem_Nb_self hmem,
      Nb_mem_gen Metric.isOpen_ball fun _ ↦ hmem⟩, ?_, ?_⟩
    · exact (Nb_mono (Metric.ball_subset_ball (min_le_left _ _))).trans hs1
    · exact (Nb_mono (Metric.ball_subset_ball (min_le_right _ _))).trans hs2
  have hne : {s | q ∈ s ∧ s ∈ gen}.Nonempty := by
    have hmem : q.val ∈ Metric.ball q.val 1 := Metric.mem_ball_self one_pos
    exact ⟨_, mem_Nb_self hmem, Nb_mem_gen Metric.isOpen_ball fun _ ↦ hmem⟩
  refine (Filter.hasBasis_biInf_principal hdir hne).to_hasBasis ?_ ?_
  · rintro s ⟨hqs, hs⟩
    obtain ⟨r, hr, h⟩ := exists_Nb_subset hs hqs
    exact ⟨r, hr, h⟩
  · intro r hr
    have hmem : q.val ∈ Metric.ball q.val r := Metric.mem_ball_self hr
    exact ⟨_, ⟨mem_Nb_self hmem, Nb_mem_gen Metric.isOpen_ball fun _ ↦ hmem⟩, subset_rfl⟩

/-- `HalfDisc` is homeomorphic to its carrier with topology `tH`. -/
def hom : @Homeomorph HalfDisc.Carrier HalfDisc tH _ :=
  @Homeomorph.mk _ _ tH _ ((WithTopology.equiv _ tH).symm) (WithTopology.continuous_toTopology tH)
    (WithTopology.continuous_ofTopology tH)

lemma nhds_toH (q : HalfDisc.Carrier) : 𝓝 (toH q) = (@nhds _ tH q).map toH :=
  (@Homeomorph.map_nhds_eq _ _ tH _ hom q).symm

lemma hasBasis_nhds_toH (q : HalfDisc.Carrier) :
    (𝓝 (toH q)).HasBasis (fun r : ℝ ↦ 0 < r) (fun r ↦ toH '' Nb q.val (Metric.ball q.val r)) := by
  rw [nhds_toH]
  exact (hasBasis_nhds q).map toH

lemma mem_nhds_toH_iff {q : HalfDisc.Carrier} {U : Set HalfDisc} :
    U ∈ 𝓝 (toH q) ↔ ∃ r > 0, ∀ q' ∈ Nb q.val (Metric.ball q.val r), toH q' ∈ U := by
  rw [(hasBasis_nhds_toH q).mem_iff]
  simp only [image_subset_iff]
  rfl

lemma mem_Nb_ball {q q' : HalfDisc.Carrier} {r : ℝ} (hr0 : 0 < r)
    (hr : q' ∈ Nb q.val (Metric.ball q.val r)) : q'.val ∈ Metric.ball q.val r := by
  rcases hr with ⟨h1, -⟩ | ⟨-, h2⟩
  · rw [h1]
    exact Metric.mem_ball_self hr0
  · exact h2

lemma continuous_pt : Continuous (pt : HalfDisc → ℝ × ℝ) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  obtain ⟨q, rfl⟩ := WithTopology.toTopology_surjective tH x
  refine Filter.tendsto_def.2 fun W hW ↦ ?_
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hW
  exact mem_nhds_toH_iff.2 ⟨ε, hε, fun q' hq' ↦ hsub (mem_Nb_ball hε hq')⟩

lemma pt_injective : Function.Injective (pt : HalfDisc → ℝ × ℝ) :=
  Subtype.val_injective.comp (WithTopology.ofTopology_injective _)

/-- The Euclidean topology, transported to `HalfDisc`. -/
@[instance_reducible] def eucTop : TopologicalSpace HalfDisc := induced pt inferInstance

lemma isEmbedding_pt : @Topology.IsEmbedding HalfDisc (ℝ × ℝ) eucTop _ pt :=
  @Topology.IsEmbedding.induced _ _ pt _ pt_injective

/-- Points in the open half plane that lie in a ball. -/
lemma exists_mem_Nb_rat (q : HalfDisc.Carrier) {r : ℝ} (hr : 0 < r) :
    ∃ q' ∈ Nb q.val (Metric.ball q.val r), 0 < q'.val.2 ∧
      q'.val ∈ range (fun p : ℚ × ℚ ↦ ((p.1 : ℝ), (p.2 : ℝ))) := by
  have hd : DenseRange (fun p : ℚ × ℚ ↦ ((p.1 : ℝ), (p.2 : ℝ))) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have ho : IsOpen (Metric.ball q.val r ∩ {y : ℝ × ℝ | 0 < y.2}) :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_snd)
  have hne : (Metric.ball q.val r ∩ {y : ℝ × ℝ | 0 < y.2}).Nonempty := by
    refine ⟨(q.val.1, q.val.2 + r / 2), ?_, ?_⟩
    · rw [Metric.mem_ball, Prod.dist_eq]
      simp [abs_of_pos hr, hr, half_lt_self hr]
    · show 0 < q.val.2 + r / 2
      have := q.2
      linarith
  obtain ⟨p, hp⟩ := hd.exists_mem_open ho hne
  exact ⟨⟨_, hp.2.le⟩, Or.inr ⟨hp.2, hp.1⟩, hp.2, p, rfl⟩

lemma pt_snd_nonneg (x : HalfDisc) : 0 ≤ (pt x).2 := (WithTopology.ofTopology x).2

/-- A subset of `HalfDisc` meeting the axis in at most one point carries the Euclidean
topology. -/
lemma isInducing_pt_of_subsingleton (U : Set HalfDisc)
    (hU : ∀ x ∈ U, ∀ y ∈ U, (pt x).2 = 0 → (pt y).2 = 0 → x = y) :
    Topology.IsInducing (fun x : U ↦ pt x.1) := by
  rw [Topology.isInducing_iff_nhds]
  rintro ⟨x, hx⟩
  obtain ⟨q, rfl⟩ := WithTopology.toTopology_surjective tH x
  refine le_antisymm ?_ ?_
  · rw [← Filter.tendsto_iff_comap]
    exact (continuous_pt.comp continuous_subtypeVal).continuousAt
  · intro s hs
    obtain ⟨u, hu, hus⟩ := (mem_nhds_subtype U _ s).1 hs
    obtain ⟨r, hr, hru⟩ := mem_nhds_toH_iff.1 hu
    refine Filter.mem_comap.2 ⟨Metric.ball q.val (if q.val.2 = 0 then r else min r q.val.2), ?_, ?_⟩
    · refine Metric.ball_mem_nhds _ ?_
      split_ifs with h
      · exact hr
      · exact lt_min hr (lt_of_le_of_ne q.2 (Ne.symm h))
    · intro y hy
      apply hus
      have key : WithTopology.ofTopology y.1 ∈ Nb q.val (Metric.ball q.val r) := by
        have hy' : (WithTopology.ofTopology y.1).val ∈ Metric.ball q.val
            (if q.val.2 = 0 then r else min r q.val.2) := hy
        by_cases h : q.val.2 = 0
        · simp only [h, ↓reduceIte] at hy'
          by_cases h' : (WithTopology.ofTopology y.1).val.2 = 0
          · have := hU _ hx _ y.2 h h'
            have h3 : WithTopology.ofTopology y.1 = q := by
              rw [← this]
            exact Or.inl ⟨by rw [h3], h⟩
          · exact Or.inr ⟨lt_of_le_of_ne (WithTopology.ofTopology y.1).2 (Ne.symm h'), hy'⟩
        · simp only [h, ↓reduceIte] at hy'
          have h1 : dist (WithTopology.ofTopology y.1).val q.val < q.val.2 :=
            hy'.trans_le (min_le_right _ _)
          have h2 : |(WithTopology.ofTopology y.1).val.2 - q.val.2| ≤
              dist (WithTopology.ofTopology y.1).val q.val := by
            rw [Prod.dist_eq, ← Real.dist_eq]
            exact le_max_right _ _
          have h3 := (abs_lt.1 (h2.trans_lt h1)).1
          refine Or.inr ⟨by linarith, Metric.ball_subset_ball (min_le_left _ _) hy'⟩
      simpa using hru _ key

/-- A basic neighbourhood in `HalfDisc`, as a subset of `HalfDisc`. -/
def NbSet (q : HalfDisc.Carrier) (r : ℝ) : Set HalfDisc :=
  WithTopology.ofTopology ⁻¹' Nb q.val (Metric.ball q.val r)

lemma isOpen_NbSet (q : HalfDisc.Carrier) {r : ℝ} (hr : 0 < r) : IsOpen (NbSet q r) :=
  isOpen_Nb Metric.isOpen_ball (fun _ ↦ Metric.mem_ball_self hr)

lemma mem_NbSet_self (q : HalfDisc.Carrier) {r : ℝ} (hr : 0 < r) : toH q ∈ NbSet q r :=
  mem_Nb_self (Metric.mem_ball_self hr)

lemma NbSet_subsingleton (q : HalfDisc.Carrier) (r : ℝ) :
    ∀ x ∈ NbSet q r, ∀ y ∈ NbSet q r, (pt x).2 = 0 → (pt y).2 = 0 → x = y := by
  intro x hx y hy hx0 hy0
  apply pt_injective
  rcases hx with ⟨h1, -⟩ | ⟨h1, -⟩
  · rcases hy with ⟨h2, -⟩ | ⟨h2, -⟩
    · exact h1.trans h2.symm
    · exact absurd hy0 h2.ne'
  · exact absurd hx0 h1.ne'

lemma continuous_toH_comp {X : Type*} [TopologicalSpace X] {f : X → ℝ × ℝ} (hf : Continuous f)
    (h0 : ∀ x, 0 ≤ (f x).2) (hloc : ∀ t, ∀ᶠ s in 𝓝 t, f s = f t ∨ 0 < (f s).2) :
    Continuous (fun x ↦ toH ⟨f x, h0 x⟩) := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  refine Filter.tendsto_def.2 fun U hU ↦ ?_
  obtain ⟨r, hr, hrU⟩ := mem_nhds_toH_iff.1 hU
  have hb : ∀ᶠ s in 𝓝 t, f s ∈ Metric.ball (f t) r :=
    hf.continuousAt.eventually (Metric.ball_mem_nhds _ hr)
  filter_upwards [hb, hloc t] with s hs1 hs2
  refine hrU _ ?_
  rcases hs2 with h | h
  · by_cases h2 : (f t).2 = 0
    · exact Or.inl ⟨h, h2⟩
    · refine Or.inr ⟨?_, hs1⟩
      show 0 < (f s).2
      rw [h]
      exact lt_of_le_of_ne (h0 t) (Ne.symm h2)
  · exact Or.inr ⟨h, hs1⟩

open DeletedRadius in
lemma pathFun_snd_nonneg {a b : ℝ × ℝ} (ha : 0 ≤ a.2) (hb : 0 ≤ b.2) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : 0 ≤ (pathFun a b t).2 := by
  unfold pathFun
  by_cases h : a.2 = b.2
  · simp only [h, ite_true]
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
  · simp only [h, ite_false]
    nlinarith [mul_nonneg h0 hb, mul_nonneg (sub_nonneg.2 h1) ha]

open DeletedRadius in
lemma pathFun_snd_pos {a b : ℝ × ℝ} (ha : 0 ≤ a.2) (hb : 0 ≤ b.2) {t : ℝ}
    (h0 : 0 < t) (h1 : t < 1) : 0 < (pathFun a b t).2 := by
  unfold pathFun
  by_cases h : a.2 = b.2
  · simp only [h, ite_true]
    nlinarith [mul_pos h0 (sub_pos.2 h1)]
  · simp only [h, ite_false]
    have : 0 < a.2 ∨ 0 < b.2 := by
      by_contra hc
      push Not at hc
      exact h (le_antisymm (hc.1) ha |>.trans (le_antisymm hc.2 hb).symm)
    rcases this with h2 | h2
    · nlinarith [mul_pos (sub_pos.2 h1) h2, mul_nonneg h0.le hb]
    · nlinarith [mul_pos h0 h2, mul_nonneg (sub_nonneg.2 h1.le) ha]

/-- Any two distinct points of `HalfDisc` are joined by an injective path. -/
lemma exists_injective_path (x y : HalfDisc) (h : x ≠ y) :
    ∃ γ : Path x y, Function.Injective γ := by
  have hne : pt x ≠ pt y := fun h' ↦ h (pt_injective h')
  have hnn : ∀ s : unitInterval, 0 ≤ (DeletedRadius.pathFun (pt x) (pt y) (s : ℝ)).2 := fun s ↦
    pathFun_snd_nonneg (pt_snd_nonneg x) (pt_snd_nonneg y) s.2.1 s.2.2
  have hloc : ∀ t : unitInterval, ∀ᶠ s : unitInterval in 𝓝 t,
      DeletedRadius.pathFun (pt x) (pt y) (s : ℝ) =
      DeletedRadius.pathFun (pt x) (pt y) (t : ℝ) ∨
      0 < (DeletedRadius.pathFun (pt x) (pt y) (s : ℝ)).2 := by
    intro t
    have hs : ∀ᶠ s : unitInterval in 𝓝 t, s = t ∨ (s ≠ 0 ∧ s ≠ 1) := by
      by_cases h0 : t = 0
      · filter_upwards [eventually_ne_nhds (a := t) (b := (1 : unitInterval))
          (by rw [h0]; exact zero_ne_one)] with s h1
        by_cases hs0 : s = 0
        · exact Or.inl (hs0.trans h0.symm)
        · exact Or.inr ⟨hs0, h1⟩
      · by_cases h1 : t = 1
        · filter_upwards [eventually_ne_nhds (a := t) (b := (0 : unitInterval))
            (by rw [h1]; exact one_ne_zero)] with s h0'
          by_cases hs1 : s = 1
          · exact Or.inl (hs1.trans h1.symm)
          · exact Or.inr ⟨h0', hs1⟩
        · filter_upwards [eventually_ne_nhds h0, eventually_ne_nhds h1] with s h0' h1'
          exact Or.inr ⟨h0', h1'⟩
    filter_upwards [hs] with s hs
    rcases hs with rfl | ⟨h0, h1⟩
    · exact Or.inl rfl
    · right
      refine pathFun_snd_pos (pt_snd_nonneg x) (pt_snd_nonneg y) ?_ ?_
      · exact lt_of_le_of_ne s.2.1 (fun h ↦ h0 (Subtype.ext h.symm))
      · exact lt_of_le_of_ne s.2.2 (fun h ↦ h1 (Subtype.ext h))
  let γ : Path x y :=
    { toFun := fun s ↦ toH ⟨DeletedRadius.pathFun (pt x) (pt y) (s : ℝ), hnn s⟩
      continuous_toFun := continuous_toH_comp
        ((DeletedRadius.continuous_pathFun _ _).comp continuous_subtypeVal) hnn
        fun t ↦ hloc t
      source' := by
        have : (⟨DeletedRadius.pathFun (pt x) (pt y) (((0 : unitInterval)) : ℝ), hnn 0⟩ :
            HalfDisc.Carrier) = WithTopology.ofTopology x :=
          Subtype.ext (by simp [DeletedRadius.pathFun_zero])
        simp only [this]
      target' := by
        have : (⟨DeletedRadius.pathFun (pt x) (pt y) (((1 : unitInterval)) : ℝ), hnn 1⟩ :
            HalfDisc.Carrier) = WithTopology.ofTopology y :=
          Subtype.ext (by simp [DeletedRadius.pathFun_one])
        simp only [this] }
  refine ⟨γ, fun s t hst ↦ ?_⟩
  have h1 : pt (γ s) = pt (γ t) := congrArg pt hst
  exact Subtype.ext (DeletedRadius.pathFun_injective hne h1)

/-- The open upper half plane in `HalfDisc`. -/
def upper : Set HalfDisc := {x | 0 < (pt x).2}

lemma isOpen_upper : IsOpen upper :=
  isOpen_lt continuous_const (continuous_snd.comp continuous_pt)

instance : MetrizableSpace upper :=
  (Topology.IsEmbedding.mk
    (isInducing_pt_of_subsingleton upper fun _ hx _ _ hx0 _ ↦ absurd hx0 hx.ne')
    (fun _ _ h ↦ Subtype.ext (pt_injective h))).metrizableSpace

instance : ParacompactSpace upper := by
  let _ : MetricSpace upper := TopologicalSpace.metrizableSpaceMetric upper
  infer_instance

/-- A locally finite open refinement of the cover of the open half plane. -/
lemma exists_locallyFinite_refinement (u : ℕ → Set HalfDisc) (hu : ∀ n, IsOpen (u n))
    (hcov : ∀ y, 0 < (pt y).2 → ∃ n, y ∈ u n) :
    ∃ G : ℕ → Set HalfDisc, (∀ n, IsOpen (G n)) ∧ (∀ n, G n ⊆ u n ∩ upper) ∧
      (∀ y, 0 < (pt y).2 → ∃ n, y ∈ G n) ∧ ∀ y, {n | y ∈ G n}.Finite := by
  obtain ⟨v, hvo, hvc, hlf, hvu⟩ := precise_refinement (fun n ↦ (Subtype.val ⁻¹' u n : Set upper))
    (fun n ↦ (hu n).preimage continuous_subtypeVal) (by
      refine eq_univ_of_forall fun y ↦ ?_
      obtain ⟨n, hn⟩ := hcov y.1 y.2
      exact mem_iUnion.2 ⟨n, hn⟩)
  refine ⟨fun n ↦ Subtype.val '' v n, fun n ↦ isOpen_upper.isOpenMap_subtypeVal _ (hvo n),
    fun n ↦ ?_, fun y hy ↦ ?_, fun y ↦ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨hvu n hz, z.2⟩
  · have : (⟨y, hy⟩ : upper) ∈ ⋃ i, v i := by rw [hvc]; trivial
    obtain ⟨n, hn⟩ := mem_iUnion.1 this
    exact ⟨n, ⟨_, hn, rfl⟩⟩
  · by_cases hy : y ∈ upper
    · refine (hlf.point_finite ⟨y, hy⟩).subset ?_
      rintro n ⟨z, hz, hzy⟩
      have : z = ⟨y, hy⟩ := Subtype.ext hzy
      exact this ▸ hz
    · refine Set.finite_empty.subset ?_
      rintro n ⟨z, -, hzy⟩
      exact absurd (hzy ▸ z.2) hy

/-- A countable open cover of `HalfDisc` has a point-finite open refinement. -/
lemma exists_pointFinite_refinement (u : ℕ → Set HalfDisc) (hu : ∀ n, IsOpen (u n))
    (hcov : ∀ x, ∃ n, x ∈ u n) :
    ∃ 𝒱 : Set (Set HalfDisc), (∀ V ∈ 𝒱, IsOpen V) ∧ (∀ x, ∃ V ∈ 𝒱, x ∈ V) ∧
      (∀ V ∈ 𝒱, ∃ n, V ⊆ u n) ∧ ∀ x, {V | V ∈ 𝒱 ∧ x ∈ V}.Finite := by
  classical
  obtain ⟨G, hGo, hGu, hGc, hGf⟩ := exists_locallyFinite_refinement u hu (fun y _ ↦ hcov y)
  have hr : ∀ (n : ℕ) (x : HalfDisc.Carrier), ∃ r : ℝ, 0 < r ∧ r ≤ 1 / ((n : ℝ) + 1) ∧
      (toH x ∈ u n → ∀ q' ∈ Nb x.val (Metric.ball x.val r), toH q' ∈ u n) := by
    intro n x
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    by_cases hx : toH x ∈ u n
    · obtain ⟨r0, hr0, h0⟩ := mem_nhds_toH_iff.1 ((hu n).mem_nhds hx)
      refine ⟨min r0 (1 / ((n : ℝ) + 1)), lt_min hr0 hn, min_le_right _ _, fun _ q' hq' ↦ h0 q' ?_⟩
      exact Nb_mono (Metric.ball_subset_ball (min_le_left _ _)) hq'
    · exact ⟨1 / ((n : ℝ) + 1), hn, le_rfl, fun h ↦ absurd h hx⟩
  choose rr hrr0 hrr1 hrr2 using hr
  let B : ℕ → Set HalfDisc.Carrier := fun n ↦
    {x | x.val.2 = 0 ∧ toH x ∈ u n ∧ ∀ k < n, toH x ∉ u k}
  let W : ℕ → Set HalfDisc := fun n ↦
    ⋃ x ∈ B n, (WithTopology.ofTopology ⁻¹' Nb x.val (Metric.ball x.val (rr n x)) : Set HalfDisc)
  have hWo : ∀ n, IsOpen (W n) := fun n ↦ isOpen_biUnion fun x _ ↦
    isOpen_Nb Metric.isOpen_ball (fun _ ↦ Metric.mem_ball_self (hrr0 n x))
  have hWu : ∀ n, W n ⊆ u n := by
    intro n y hy
    obtain ⟨x, hxB, hyx⟩ := mem_iUnion₂.1 hy
    have := hrr2 n x hxB.2.1 (WithTopology.ofTopology y) hyx
    simpa using this
  have hWB : ∀ n y, y ∈ W n → (pt y).2 = 0 → WithTopology.ofTopology y ∈ B n := by
    intro n y hy hy0
    obtain ⟨x, hxB, hyx⟩ := mem_iUnion₂.1 hy
    rcases hyx with ⟨h1, -⟩ | ⟨h1, -⟩
    · have : WithTopology.ofTopology y = x := Subtype.ext h1
      rw [this]; exact hxB
    · exact absurd hy0 h1.ne'
  have hWsmall : ∀ n y, y ∈ W n → 0 < (pt y).2 → (pt y).2 < 1 / ((n : ℝ) + 1) := by
    intro n y hy hy0
    obtain ⟨x, hxB, hyx⟩ := mem_iUnion₂.1 hy
    rcases hyx with ⟨h1, -⟩ | ⟨-, h2⟩
    · have h5 : (pt y).2 = 0 := by
        rw [show pt y = x.val from h1]
        exact hxB.1
      exact absurd h5 hy0.ne'
    · have h3 : |(pt y).2 - x.val.2| ≤ dist (pt y) x.val := by
        rw [Prod.dist_eq, ← Real.dist_eq]
        exact le_max_right _ _
      have h4 : dist (pt y) x.val < rr n x := h2
      rw [hxB.1, sub_zero, abs_of_pos hy0] at h3
      exact (h3.trans_lt h4).trans_le (hrr1 n x)
  refine ⟨range G ∪ range W, ?_, ?_, ?_, ?_⟩
  · rintro V (⟨n, rfl⟩ | ⟨n, rfl⟩)
    exacts [hGo n, hWo n]
  · intro x
    by_cases hx : 0 < (pt x).2
    · obtain ⟨n, hn⟩ := hGc x hx
      exact ⟨G n, Or.inl ⟨n, rfl⟩, hn⟩
    · have hx0 : (pt x).2 = 0 := le_antisymm (not_lt.1 hx) (pt_snd_nonneg x)
      obtain ⟨q, rfl⟩ := WithTopology.toTopology_surjective tH x
      have hex : ∃ n, toH q ∈ u n := hcov _
      refine ⟨W (Nat.find hex), Or.inr ⟨_, rfl⟩, mem_iUnion₂.2 ⟨q, ⟨hx0, Nat.find_spec hex,
        fun k hk ↦ Nat.find_min hex hk⟩, Or.inl ⟨rfl, hx0⟩⟩⟩
  · rintro V (⟨n, rfl⟩ | ⟨n, rfl⟩)
    exacts [⟨n, fun a ha ↦ (hGu n ha).1⟩, ⟨n, hWu n⟩]
  · intro x
    have hfin : {n | x ∈ W n}.Finite := by
      by_cases hx : 0 < (pt x).2
      · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hx
        refine (Set.finite_Iio N).subset fun n hn ↦ ?_
        have := hWsmall n x hn hx
        by_contra hnN
        have hNn : N ≤ n := not_lt.1 hnN
        have : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
          gcongr
        linarith
      · have hx0 : (pt x).2 = 0 := le_antisymm (not_lt.1 hx) (pt_snd_nonneg x)
        refine Set.Subsingleton.finite ?_
        intro n hn m hm
        have h1 := hWB n x hn hx0
        have h2 := hWB m x hm hx0
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact h2.2.2 n h (by simpa using h1.2.1)
        · exact h1.2.2 m h (by simpa using h2.2.1)
    refine ((hGf x).image G |>.union (hfin.image W)).subset ?_
    rintro V ⟨(⟨n, rfl⟩ | ⟨n, rfl⟩), hxV⟩
    · exact Or.inl ⟨n, hxV, rfl⟩
    · exact Or.inr ⟨n, hxV, rfl⟩

lemma eventually_eq_or_mem_Ioo (t : unitInterval) :
    ∀ᶠ s : unitInterval in 𝓝 t, s = t ∨ (0 < (s : ℝ) ∧ (s : ℝ) < 1) := by
  have hs : ∀ᶠ s : unitInterval in 𝓝 t, s = t ∨ (s ≠ 0 ∧ s ≠ 1) := by
    by_cases h0 : t = 0
    · filter_upwards [eventually_ne_nhds (a := t) (b := (1 : unitInterval))
        (by rw [h0]; exact zero_ne_one)] with s h1
      by_cases hs0 : s = 0
      · exact Or.inl (hs0.trans h0.symm)
      · exact Or.inr ⟨hs0, h1⟩
    · by_cases h1 : t = 1
      · filter_upwards [eventually_ne_nhds (a := t) (b := (0 : unitInterval))
          (by rw [h1]; exact one_ne_zero)] with s h0'
        by_cases hs1 : s = 1
        · exact Or.inl (hs1.trans h1.symm)
        · exact Or.inr ⟨h0', hs1⟩
      · filter_upwards [eventually_ne_nhds h0, eventually_ne_nhds h1] with s h0' h1'
        exact Or.inr ⟨h0', h1'⟩
  filter_upwards [hs] with s hs
  rcases hs with rfl | ⟨h0, h1⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨lt_of_le_of_ne s.2.1 (fun h ↦ h0 (Subtype.ext h.symm)),
      lt_of_le_of_ne s.2.2 (fun h ↦ h1 (Subtype.ext h))⟩

/-- The straight segment from `a` to `b`. -/
def segPt (a b : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))

lemma continuous_segPt (a b : ℝ × ℝ) : Continuous (segPt a b) := by
  unfold segPt; fun_prop

lemma segPt_zero (a b : ℝ × ℝ) : segPt a b 0 = a := by simp [segPt]

lemma segPt_one (a b : ℝ × ℝ) : segPt a b 1 = b := by simp [segPt]

lemma segPt_injective {a b : ℝ × ℝ} (hab : a ≠ b) : Function.Injective (segPt a b) := by
  intro s t hst
  have h1 := congrArg Prod.fst hst
  have h2 := congrArg Prod.snd hst
  simp only [segPt] at h1 h2
  by_contra hne
  apply hab
  have : (s - t) ≠ 0 := sub_ne_zero.2 hne
  refine Prod.ext ?_ ?_
  · have : (s - t) * (b.1 - a.1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h ‹s - t ≠ 0›
    · linarith
  · have : (s - t) * (b.2 - a.2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h ‹s - t ≠ 0›
    · linarith

lemma segPt_mem_ball {a b c : ℝ × ℝ} {r : ℝ} (ha : a ∈ Metric.ball c r) (hb : b ∈ Metric.ball c r)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : segPt a b t ∈ Metric.ball c r := by
  have := (convex_ball c r) ha hb (sub_nonneg.2 h1) h0 (by ring)
  convert this using 1
  ext <;> simp [segPt] <;> ring

lemma pt_mem_ball_of_mem_NbSet {q : HalfDisc.Carrier} {r : ℝ} (hr : 0 < r) {x : HalfDisc}
    (hx : x ∈ NbSet q r) : pt x ∈ Metric.ball q.val r :=
  mem_Nb_ball hr hx

/-- The basic neighbourhoods are injectively path connected. -/
lemma injectivelyPathConnected_NbSet (q : HalfDisc.Carrier) {r : ℝ} (hr : 0 < r) :
    InjectivelyPathConnectedSpace (NbSet q r) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  have hxy' : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
  set a := pt x.1 with ha
  set b := pt y.1 with hb
  have hne : a ≠ b := fun h ↦ hxy' (pt_injective h)
  have hnn : ∀ s : unitInterval, 0 ≤ (segPt a b (s : ℝ)).2 := fun s ↦ by
    have := pt_snd_nonneg x.1
    have := pt_snd_nonneg y.1
    have := s.2.1
    have := s.2.2
    simp only [segPt]
    nlinarith [mul_nonneg s.2.1 (pt_snd_nonneg y.1), mul_nonneg (sub_nonneg.2 s.2.2)
      (pt_snd_nonneg x.1)]
  have hpos : ∀ s : ℝ, 0 < s → s < 1 → 0 < (segPt a b s).2 := by
    intro s h0 h1
    have h2 : 0 < a.2 ∨ 0 < b.2 := by
      by_contra hc
      push Not at hc
      have h3 : (pt x.1).2 = 0 := le_antisymm hc.1 (pt_snd_nonneg x.1)
      have h4 : (pt y.1).2 = 0 := le_antisymm hc.2 (pt_snd_nonneg y.1)
      exact hxy' (NbSet_subsingleton q r _ x.2 _ y.2 h3 h4)
    have h5 := pt_snd_nonneg x.1
    have h6 := pt_snd_nonneg y.1
    simp only [segPt]
    rcases h2 with h2 | h2
    · nlinarith [mul_pos (sub_pos.2 h1) h2, mul_nonneg h0.le h6]
    · nlinarith [mul_pos h0 h2, mul_nonneg (sub_nonneg.2 h1.le) h5]
  let γ0 : unitInterval → HalfDisc := fun s ↦ toH ⟨segPt a b (s : ℝ), hnn s⟩
  have hcont : Continuous γ0 := continuous_toH_comp
    ((continuous_segPt a b).comp continuous_subtypeVal) hnn fun t ↦ by
      filter_upwards [eventually_eq_or_mem_Ioo t] with s hs
      rcases hs with rfl | ⟨h0, h1⟩
      · exact Or.inl rfl
      · exact Or.inr (hpos _ h0 h1)
  have hx0 : (⟨segPt a b (((0 : unitInterval)) : ℝ), hnn 0⟩ : HalfDisc.Carrier) =
      WithTopology.ofTopology x.1 := Subtype.ext (by simp [segPt_zero, ha])
  have hy1 : (⟨segPt a b (((1 : unitInterval)) : ℝ), hnn 1⟩ : HalfDisc.Carrier) =
      WithTopology.ofTopology y.1 := Subtype.ext (by simp [segPt_one, hb])
  have hmem : ∀ s : unitInterval, γ0 s ∈ NbSet q r := by
    intro s
    rcases s.2.1.eq_or_lt with h0 | h0
    · have : s = 0 := Subtype.ext h0.symm
      subst this
      have : γ0 0 = x.1 := by
        show toH _ = _
        rw [hx0]
      rw [this]; exact x.2
    · rcases s.2.2.eq_or_lt with h1 | h1
      · have : s = 1 := Subtype.ext h1
        subst this
        have : γ0 1 = y.1 := by
          show toH _ = _
          rw [hy1]
        rw [this]; exact y.2
      · exact Or.inr ⟨hpos _ h0 h1, segPt_mem_ball (pt_mem_ball_of_mem_NbSet hr x.2)
          (pt_mem_ball_of_mem_NbSet hr y.2) s.2.1 s.2.2⟩
  let γ : Path x y :=
    { toFun := fun s ↦ ⟨γ0 s, hmem s⟩
      continuous_toFun := hcont.subtype_mk _
      source' := Subtype.ext (by
        show toH _ = _
        rw [hx0])
      target' := Subtype.ext (by
        show toH _ = _
        rw [hy1]) }
  refine ⟨γ, fun s t hst ↦ ?_⟩
  have h1 : pt (γ0 s) = pt (γ0 t) := congrArg (fun z : NbSet q r ↦ pt z.1) hst
  exact Subtype.ext (segPt_injective hne h1)

end PiBase.HalfDisc
