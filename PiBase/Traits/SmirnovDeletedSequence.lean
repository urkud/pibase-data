module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.StronglyChoquetSpace
public import PiBase.Properties.CutPointSpace
public import PiBase.Properties.SigmaConnectedSpace
public import PiBase.Properties.HasCoarserSeparableMetrizableTopology
public import PiBase.Properties.LocallyOrderableSpace
public import PiBase.Properties.DevelopableSpace
public import PiBase.Properties.FixedPointProperty
public import PiBase.Properties.RothbergerSpace
public import PiBase.Properties.CozeroComplementedSpace
public import PiBase.Properties.TotallyPathDisconnectedSpace
public import PiBase.Properties.PrepathConnectedSpace
public import PiBase.Properties.PseudocompactSpace
public import PiBase.Properties.SemiregularSpace
public import PiBase.Spaces.SmirnovDeletedSequence
public import PiBase.Lemmas.RealCountable
public import PiBase.Lemmas.Rothberger
public import PiBase.Theorems.T000484
public import PiBase.Theorems.T000541

/-!
# Traits of `SmirnovDeletedSequence` (S000056)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.SmirnovDeletedSequence

/-- The deleted sequence `K = {1 / n : n ≥ 1}`. -/
private abbrev K : Set ℝ := {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = 1 / n}

/-- The topology defining `SmirnovDeletedSequence`. -/
private abbrev tt : TopologicalSpace ℝ := generateFrom
  {S | ∃ (U B : Set ℝ), IsOpen U ∧ (B ⊆ {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = 1 / n}) ∧
    S = {x : ℝ | x ∈ U ∧ x ∉ B}}

private abbrev ofT : SmirnovDeletedSequence → ℝ := WithTopology.ofTopology
private abbrev toT : ℝ → SmirnovDeletedSequence := WithTopology.toTopology tt

private lemma K_countable : K.Countable := by
  have : K = range fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) := by
    ext x
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n - 1, by show (1 : ℝ) / ((n - 1 + 1 : ℕ) : ℝ) = 1 / n; rw [Nat.sub_add_cancel hn]⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n + 1, n.succ_pos, rfl⟩
  rw [this]
  exact countable_range _

private lemma zero_notMem_K : (0 : ℝ) ∉ K := by
  rintro ⟨n, hn, h⟩
  have : (0 : ℝ) < 1 / n := by positivity
  linarith

private lemma one_div_mem_K {n : ℕ} (hn : 0 < n) : (1 / n : ℝ) ∈ K := ⟨n, hn, rfl⟩

private lemma exists_isolating {x : ℝ} (hx : x ≠ 0) :
    ∃ δ > 0, ∀ y ∈ K, dist y x < δ → y = x := by
  have hx' : 0 < |x| / 2 := by positivity
  have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hx'))
  set F : Set ℝ := (fun n : ℕ ↦ (1 : ℝ) / n) '' (Finset.range N : Set ℕ) with hF
  have hFfin : (F \ {x}).Finite := (((Finset.range N).finite_toSet).image _).sdiff
  obtain ⟨δ', hδ', hball⟩ := Metric.isOpen_iff.1 hFfin.isClosed.isOpen_compl x
    (fun h ↦ h.2 rfl)
  refine ⟨min δ' (|x| / 2), lt_min hδ' hx', fun y hy hyd ↦ ?_⟩
  obtain ⟨n, hn, rfl⟩ := hy
  by_contra hne
  have hyx : dist (1 / (n : ℝ)) x < |x| / 2 := hyd.trans_le (min_le_right _ _)
  have hnN : n < N := by
    by_contra! hNn
    have h1 := hN n hNn
    have h2 := abs_sub_abs_le_abs_sub x (1 / (n : ℝ))
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / n), abs_sub_comm, ← Real.dist_eq] at h2
    linarith
  exact hball (Metric.mem_ball.2 (hyd.trans_le (min_le_left _ _)))
    ⟨⟨n, Finset.mem_coe.2 (Finset.mem_range.2 hnN), rfl⟩, hne⟩

private lemma isOpen_tt_iff {W : Set ℝ} : IsOpen[tt] W ↔ ∀ x ∈ W, ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧
    V \ K ⊆ W ∧ (x ≠ 0 → V ⊆ W) := by
  constructor
  · intro h
    induction h with
    | basic S hS =>
      obtain ⟨U, B, hU, hB, rfl⟩ := hS
      rintro x ⟨hxU, hxB⟩
      by_cases hx0 : x = 0
      · exact ⟨U, hU, hxU, fun y hy ↦ ⟨hy.1, fun h ↦ hy.2 (hB h)⟩, fun h ↦ absurd hx0 h⟩
      · obtain ⟨δ, hδ, hiso⟩ := exists_isolating hx0
        refine ⟨U ∩ Metric.ball x δ, hU.inter Metric.isOpen_ball, ⟨hxU, Metric.mem_ball_self hδ⟩,
          fun y hy ↦ ⟨hy.1.1, fun h ↦ hy.2 (hB h)⟩, fun _ y hy ↦ ⟨hy.1, fun h ↦ ?_⟩⟩
        have := hiso y (hB h) hy.2
        exact hxB (this ▸ h)
    | univ => exact fun x _ ↦ ⟨univ, isOpen_univ, trivial, by simp, fun _ ↦ by simp⟩
    | inter S T _ _ hS hT =>
      rintro x ⟨hxS, hxT⟩
      obtain ⟨V, hV, hxV, hV1, hV2⟩ := hS x hxS
      obtain ⟨V', hV', hxV', hV1', hV2'⟩ := hT x hxT
      refine ⟨V ∩ V', hV.inter hV', ⟨hxV, hxV'⟩, fun y hy ↦ ⟨hV1 ⟨hy.1.1, hy.2⟩,
        hV1' ⟨hy.1.2, hy.2⟩⟩, fun hx0 y hy ↦ ⟨hV2 hx0 hy.1, hV2' hx0 hy.2⟩⟩
    | sUnion S _ h =>
      rintro x ⟨T, hT, hxT⟩
      obtain ⟨V, hV, hxV, hV1, hV2⟩ := h T hT x hxT
      exact ⟨V, hV, hxV, hV1.trans (subset_sUnion_of_mem hT),
        fun hx0 ↦ (hV2 hx0).trans (subset_sUnion_of_mem hT)⟩
  · intro h
    choose! V hV hxV hV1 hV2 using h
    have : W = ⋃ x ∈ W, {y | y ∈ V x ∧ y ∉ V x \ W} := by
      refine Subset.antisymm (fun x hx ↦ mem_biUnion hx ⟨hxV x hx, fun h ↦ h.2 hx⟩) ?_
      refine iUnion₂_subset fun x hx y hy ↦ ?_
      by_contra hyW
      exact hy.2 ⟨hy.1, hyW⟩
    rw [this]
    refine @isOpen_biUnion ℝ _ tt _ _ fun x hx ↦ isOpen_generateFrom_of_mem ⟨V x, V x \ W,
      hV x hx, fun y hy ↦ ?_, rfl⟩
    by_contra hyK
    exact hy.2 (hV1 x hx ⟨hy.1, hyK⟩)

private lemma isOpen_iff {s : Set SmirnovDeletedSequence} :
    IsOpen s ↔ ∀ x ∈ s, ∃ V : Set ℝ, IsOpen V ∧ ofT x ∈ V ∧ (∀ y ∈ V, y ∉ K → toT y ∈ s) ∧
      (ofT x ≠ 0 → ∀ y ∈ V, toT y ∈ s) := by
  rw [WithTopology.isOpen_iff, isOpen_tt_iff]
  constructor
  · intro h x hx
    obtain ⟨V, hV, hxV, h1, h2⟩ := h (ofT x) hx
    exact ⟨V, hV, hxV, fun y hy hyK ↦ h1 ⟨hy, hyK⟩, fun h0 y hy ↦ h2 h0 hy⟩
  · intro h y hy
    obtain ⟨V, hV, hxV, h1, h2⟩ := h (toT y) hy
    exact ⟨V, hV, hxV, fun z hz ↦ h1 z hz.1 hz.2, h2⟩

private lemma continuous_ofT : Continuous ofT :=
  continuous_def.2 fun U hU ↦ isOpen_iff.2 fun _ hx ↦
    ⟨U, hU, hx, fun _ hy _ ↦ hy, fun _ _ hy ↦ hy⟩

private lemma continuousAt_toT {y : ℝ} (hy : y ≠ 0) : ContinuousAt toT y := by
  intro s hs
  obtain ⟨o, hos, ho, hyo⟩ := mem_nhds_iff.1 hs
  obtain ⟨V, hV, hyV, -, h2⟩ := isOpen_iff.1 ho (toT y) hyo
  rw [mem_map]
  exact mem_of_superset (hV.mem_nhds hyV) fun z hz ↦ hos (h2 hy z hz)

private lemma continuous_toT_comp {Y : Type*} [TopologicalSpace Y] {g : Y → ℝ}
    (hg : Continuous g) (h0 : ∀ y, g y ≠ 0) : Continuous fun y ↦ toT (g y) :=
  continuous_iff_continuousAt.2 fun y ↦ (continuousAt_toT (h0 y)).comp hg.continuousAt

private lemma exists_mem_diff_K {V : Set ℝ} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ y ∈ V, y ∉ K := exists_mem_isOpen_diff_of_countable hV hne K_countable

private lemma dense_preimage_ofT {D : Set ℝ} (hD : IsOpen D) (hdense : Dense D) :
    Dense (ofT ⁻¹' D) := by
  intro x
  rw [mem_closure_iff]
  intro o ho hxo
  obtain ⟨V, hV, hxV, h1, -⟩ := isOpen_iff.1 ho x hxo
  obtain ⟨y, hyV, hyK⟩ := exists_mem_diff_K (hV.inter hD)
    (hdense.inter_open_nonempty V hV ⟨_, hxV⟩)
  exact ⟨toT y, h1 y hyV.1 hyK, hyV.2⟩


private lemma isOpen_preimage_ofT_compl_K : IsOpen (ofT ⁻¹' Kᶜ) := by
  refine isOpen_iff.2 fun x hx ↦ ?_
  by_cases hx0 : ofT x = 0
  · exact ⟨univ, isOpen_univ, trivial, fun y _ hy ↦ hy, fun h ↦ absurd hx0 h⟩
  · obtain ⟨δ, hδ, hiso⟩ := exists_isolating hx0
    refine ⟨Metric.ball (ofT x) δ, Metric.isOpen_ball, Metric.mem_ball_self hδ,
      fun y _ hy ↦ hy, fun _ y hy hyK ↦ hx (hiso y hyK hy ▸ hyK)⟩

private lemma isClosed_preimage_ofT_K : IsClosed (ofT ⁻¹' K) :=
  isOpen_compl_iff.1 isOpen_preimage_ofT_compl_K

private lemma exists_one_div_mem {V : Set ℝ} (hV : V ∈ 𝓝 (0 : ℝ)) :
    ∃ n : ℕ, 0 < n ∧ (1 / n : ℝ) ∈ V := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_one_div_atTop_nhds_zero_nat.eventually hV)
  exact ⟨max N 1, lt_of_lt_of_le one_pos (le_max_right _ _), hN _ (le_max_left _ _)⟩


private lemma continuous_comp_toT (f : C(SmirnovDeletedSequence, ℝ)) :
    Continuous fun y ↦ f (toT y) := by
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  by_cases hy : y = 0
  · subst hy
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hnb : {x | dist (f x) (f (toT 0)) < ε / 2} ∈ 𝓝 (toT 0) :=
      (isOpen_lt (f.continuous.dist continuous_const) continuous_const).mem_nhds
        (by simpa using half_pos hε)
    obtain ⟨o, hos, ho, h0o⟩ := mem_nhds_iff.1 hnb
    obtain ⟨V, hV, hxV, h1, -⟩ := isOpen_iff.1 ho _ h0o
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV 0 hxV
    refine ⟨δ, hδ, fun {z} hz ↦ ?_⟩
    have hz' : z ∈ V := hball hz
    by_cases hzK : z ∈ K
    · have hz0 : z ≠ 0 := fun h ↦ zero_notMem_K (h ▸ hzK)
      have hc : ContinuousAt (fun y ↦ f (toT y)) z :=
        f.continuous.continuousAt.comp (continuousAt_toT hz0)
      rw [Metric.continuousAt_iff] at hc
      obtain ⟨η, hη, hηz⟩ := hc (ε / 2) (half_pos hε)
      obtain ⟨w, hw, hwK⟩ := exists_mem_diff_K
        ((Metric.isOpen_ball (x := z) (ε := η)).inter (Metric.isOpen_ball (x := (0 : ℝ)) (ε := δ)))
        ⟨z, Metric.mem_ball_self hη, hz⟩
      have h1' := hηz (show dist w z < η from hw.1)
      have h2' : dist (f (toT w)) (f (toT 0)) < ε / 2 := hos (h1 w (hball hw.2) hwK)
      calc dist (f (toT z)) (f (toT 0))
          ≤ dist (f (toT z)) (f (toT w)) + dist (f (toT w)) (f (toT 0)) := dist_triangle _ _ _
        _ < ε := by
          rw [dist_comm] at h1'
          linarith
    · have := hos (h1 z hz' hzK)
      change dist (f (toT z)) (f (toT 0)) < ε / 2 at this
      linarith
  · exact f.continuous.continuousAt.comp (continuousAt_toT hy)

private lemma dense_union_compl_closure (U : Set ℝ) :
    Dense (U ∪ (closure U)ᶜ) := by
  rw [dense_iff_inter_open]
  intro o ho hne
  by_cases h : (o ∩ U).Nonempty
  · obtain ⟨x, hx⟩ := h
    exact ⟨x, hx.1, Or.inl hx.2⟩
  · rw [not_nonempty_iff_eq_empty] at h
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, hx, Or.inr fun hxc ↦ ?_⟩
    have := ho.inter_closure ⟨hx, hxc⟩
    rw [h, closure_empty] at this
    exact this

private lemma isInducing_ofT_subtype (S : Set ℝ)
    (hS : ∀ W : Set SmirnovDeletedSequence, IsOpen W → ∀ x ∈ W, ofT x ∈ S →
      ∃ V : Set ℝ, IsOpen V ∧ ofT x ∈ V ∧ ∀ y ∈ V, y ∈ S → toT y ∈ W) :
    Topology.IsInducing fun u : (ofT ⁻¹' S : Set SmirnovDeletedSequence) ↦ ofT u.1 := by
  refine ⟨?_⟩
  apply TopologicalSpace.ext
  ext s
  rw [isOpen_induced_iff]
  constructor
  · intro hs
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hs
    have : ∀ u : (ofT ⁻¹' S : Set SmirnovDeletedSequence), ∃ V : Set ℝ,
        u ∈ Subtype.val ⁻¹' W → IsOpen V ∧ ofT u.1 ∈ V ∧ ∀ y ∈ V, y ∈ S → toT y ∈ W := fun u ↦ by
      by_cases hu : u ∈ Subtype.val ⁻¹' W
      · obtain ⟨V, hV, h1, h2⟩ := hS W hW u.1 hu u.2
        exact ⟨V, fun _ ↦ ⟨hV, h1, h2⟩⟩
      · exact ⟨∅, fun h ↦ absurd h hu⟩
    choose V hV using this
    refine ⟨⋃ u ∈ Subtype.val ⁻¹' W, V u, isOpen_biUnion fun u hu ↦ (hV u hu).1, ?_⟩
    ext w
    simp only [mem_preimage, mem_iUnion]
    constructor
    · rintro ⟨u, hu, hw⟩
      exact (hV u hu).2.2 _ hw w.2
    · intro hw
      exact ⟨w, hw, (hV w hw).2.1⟩
  · rintro ⟨t, ht, rfl⟩
    exact (ht.preimage continuous_ofT).preimage continuous_subtypeVal

private lemma orderableSpace_preimage_compl (N : Set ℝ) (hN : N.Countable)
    (hS : ∀ W : Set SmirnovDeletedSequence, IsOpen W → ∀ x ∈ W, ofT x ∈ Nᶜ →
      ∃ V : Set ℝ, IsOpen V ∧ ofT x ∈ V ∧ ∀ y ∈ V, y ∈ Nᶜ → toT y ∈ W) :
    OrderableSpace (ofT ⁻¹' Nᶜ : Set SmirnovDeletedSequence) := by
  have hind := isInducing_ofT_subtype Nᶜ hS
  set e : (ofT ⁻¹' Nᶜ : Set SmirnovDeletedSequence) → ℝ := fun u ↦ ofT u.1 with he
  have hinj : Function.Injective e := fun u v h ↦
    Subtype.ext (WithTopology.ofTopology_injective _ h)
  let _ : LinearOrder (ofT ⁻¹' Nᶜ : Set SmirnovDeletedSequence) := LinearOrder.lift' e hinj
  refine ⟨⟨inferInstance, ?_⟩⟩
  rw [hind.eq_induced]
  refine induced_orderTopology e Iff.rfl fun {x y} hxy ↦ ?_
  obtain ⟨b, hb, hbN⟩ := exists_mem_isOpen_diff_of_countable (U := Ioo x y) isOpen_Ioo
    (nonempty_Ioo.2 hxy) hN
  exact ⟨⟨toT b, hbN⟩, hb⟩

/-- S000056 has P000010 false. -/
@[pibase_trait]
theorem not_semiregularSpace : ¬SemiregularSpace SmirnovDeletedSequence := by
  rintro ⟨B, hB, hreg⟩
  obtain ⟨b, hb, h0b, hbO⟩ := hB.exists_subset_of_mem_open (a := toT 0)
    (show ofT (toT 0) ∉ K from zero_notMem_K) isOpen_preimage_ofT_compl_K
  obtain ⟨V, hV, hxV, h1, -⟩ := isOpen_iff.1 (hB.isOpen hb) _ h0b
  have h2 : ofT ⁻¹' V ⊆ b := by
    rw [← hreg b hb]
    refine interior_maximal (fun x hx ↦ ?_) (hV.preimage continuous_ofT)
    rw [mem_closure_iff]
    intro o ho hxo
    obtain ⟨V', hV', hxV', h1', -⟩ := isOpen_iff.1 ho x hxo
    obtain ⟨y, hyV, hyK⟩ := exists_mem_diff_K (hV.inter hV') ⟨_, hx, hxV'⟩
    exact ⟨toT y, h1' y hyV.2 hyK, h1 y hyV.1 hyK⟩
  obtain ⟨n, hn, hnV⟩ := exists_one_div_mem (hV.mem_nhds hxV)
  exact hbO (h2 (show ofT (toT (1 / n : ℝ)) ∈ V from hnV)) (one_div_mem_K hn)


/-- S000056 has P000017. -/
@[pibase_trait]
theorem sigmaCompactSpace : SigmaCompactSpace SmirnovDeletedSequence := by
  let A : ℕ → Set ℝ := fun n ↦ {x | |x| ≤ n + 1 ∧ 1 / ((n : ℝ) + 1) ≤ |x|}
  have hA : ∀ n, IsCompact (A n) := fun n ↦ by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_abs continuous_const).inter
        (isClosed_le continuous_const continuous_abs)
    · refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := n + 1)).subset fun x hx ↦ ?_
      simpa [Real.dist_eq] using hx.1
  refine ⟨⟨fun n ↦ {toT 0} ∪ toT '' A n, fun n ↦ isCompact_singleton.union ?_, ?_⟩⟩
  · refine (hA n).image_of_continuousOn fun y hy ↦ (continuousAt_toT ?_).continuousWithinAt
    rintro rfl
    have := hy.2
    rw [abs_zero] at this
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · refine eq_univ_of_forall fun x ↦ mem_iUnion.2 ?_
    by_cases h0 : ofT x = 0
    · exact ⟨0, Or.inl (WithTopology.ofTopology_injective _ h0)⟩
    · have hpos : 0 < |ofT x| := abs_pos.2 h0
      obtain ⟨n, hn⟩ := exists_nat_ge (max |ofT x| (1 / |ofT x|))
      refine ⟨n, Or.inr ⟨ofT x, ⟨?_, ?_⟩, rfl⟩⟩
      · linarith [le_max_left |ofT x| (1 / |ofT x|)]
      · have h1 : 1 / |ofT x| ≤ n := (le_max_right _ _).trans hn
        rw [div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ hpos] at h1
        nlinarith

/-- S000056 has P000022 false. -/
@[pibase_trait]
theorem not_pseudocompactSpace : ¬PseudocompactSpace SmirnovDeletedSequence := by
  rintro ⟨h⟩
  obtain ⟨C, hC⟩ := h ⟨ofT, continuous_ofT⟩
  have := hC (toT (|C| + 1))
  change |(|C| + 1)| ≤ C at this
  rw [abs_of_pos (by positivity)] at this
  linarith [le_abs_self C]


/-- S000056 has P000037 false. -/
@[pibase_trait]
theorem not_prepathConnectedSpace : ¬PrepathConnectedSpace SmirnovDeletedSequence := by
  rintro ⟨h⟩
  obtain ⟨γ⟩ := h (toT (-1)) (toT 1)
  set g : unitInterval → ℝ := fun s ↦ ofT (γ s) with hg
  have hgc : Continuous g := continuous_ofT.comp γ.continuous
  set Z : Set unitInterval := γ ⁻¹' (ofT ⁻¹' K) with hZ
  have hZc : IsClosed Z := isClosed_preimage_ofT_K.preimage γ.continuous
  have hg0 : g 0 = -1 := by simp [hg]
  have hg1 : g 1 = 1 := by simp [hg]
  have hKsub : K ⊆ g '' Z := by
    rintro k hk
    have hk1 : k ∈ Icc (g 0) (g 1) := by
      obtain ⟨n, hn, rfl⟩ := hk
      rw [hg0, hg1]
      constructor
      · have : (0 : ℝ) ≤ 1 / n := by positivity
        linarith
      · rw [div_le_one (by exact_mod_cast hn)]
        exact_mod_cast hn
    obtain ⟨s, hs⟩ := intermediate_value_univ 0 1 hgc hk1
    exact ⟨s, by show g s ∈ K; rw [hs]; exact hk, hs⟩
  have hKc : IsCompact K := by
    have : K = g '' Z := Subset.antisymm hKsub (by
      rintro _ ⟨s, hs, rfl⟩
      exact hs)
    rw [this]
    exact hZc.isCompact.image hgc
  have h0 : (0 : ℝ) ∈ closure K := by
    refine mem_closure_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n ↦ ?_)
    exact ⟨n + 1, n.succ_pos, by push_cast; rfl⟩
  rw [hKc.isClosed.closure_eq] at h0
  exact zero_notMem_K h0


/-- S000056 has P000041 false. -/
@[pibase_trait]
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace SmirnovDeletedSequence := by
  intro h
  obtain ⟨W, ⟨hWo, hW0, hWc⟩, hWO⟩ := ((h.open_connected_basis (toT 0)).mem_iff).1
    (isOpen_preimage_ofT_compl_K.mem_nhds (show ofT (toT 0) ∉ K from zero_notMem_K))
  obtain ⟨V, hV, hxV, h1, -⟩ := isOpen_iff.1 hWo _ hW0
  obtain ⟨n, hn, hnV⟩ := exists_one_div_mem (hV.mem_nhds hxV)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV _ hnV
  obtain ⟨y, hy, hyK⟩ := exists_mem_diff_K (hV.inter (isOpen_Ioi (a := (1 / n : ℝ))))
    ⟨1 / n + ε / 2, hball (by simp [abs_of_pos hε]; linarith), by simp [hε]⟩
  have hpos : (0 : ℝ) < 1 / n := by positivity
  have := hWc.isPreconnected (ofT ⁻¹' Iio (1 / n)) (ofT ⁻¹' Ioi (1 / n))
    (isOpen_Iio.preimage continuous_ofT) (isOpen_Ioi.preimage continuous_ofT)
    (fun x hx ↦ ?_) ⟨toT 0, hW0, hpos⟩ ⟨toT y, h1 y hy.1 hyK, hy.2⟩
  · obtain ⟨x, -, hx1, hx2⟩ := this
    exact lt_asymm hx1 hx2
  · have hxK : ofT x ∉ K := hWO hx
    rcases lt_trichotomy (ofT x) (1 / n) with h | h | h
    · exact Or.inl h
    · exact absurd (h ▸ one_div_mem_K hn) hxK
    · exact Or.inr h


/-- S000056 has P000046 false. -/
@[pibase_trait]
theorem not_totallyPathDisconnectedSpace :
    ¬TotallyPathDisconnectedSpace SmirnovDeletedSequence := by
  rintro ⟨h⟩
  let γ : C(unitInterval, SmirnovDeletedSequence) :=
    ⟨fun s ↦ toT (-1 - s), continuous_toT_comp (by fun_prop) fun s ↦ by
      have := s.2.1
      intro h
      linarith⟩
  have := congrArg ofT (h γ 0 1)
  simp [γ] at this
  norm_num at this


/-- S000056 has P000061. -/
@[pibase_trait]
theorem cozeroComplementedSpace : CozeroComplementedSpace SmirnovDeletedSequence := by
  refine ⟨fun f ↦ ?_⟩
  set F : C(ℝ, ℝ) := ⟨fun y ↦ f (toT y), continuous_comp_toT f⟩ with hF
  set U : Set ℝ := {y | F y ≠ 0} with hUdef
  have hU : IsOpen U := isOpen_ne_fun F.continuous continuous_const
  have hfU : {x | f x ≠ 0} = ofT ⁻¹' U := rfl
  by_cases hne : U.Nonempty
  · refine ⟨⟨fun x ↦ Metric.infDist (ofT x) (closure U),
      (Metric.continuous_infDist_pt _).comp continuous_ofT⟩, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro x hx hx'
      exact hx' (Metric.infDist_zero_of_mem (subset_closure (show ofT x ∈ U from hx)))
    · refine (dense_preimage_ofT (hU.union isClosed_closure.isOpen_compl)
        (dense_union_compl_closure U)).mono fun x hx ↦ ?_
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr fun h0 ↦ hx ((isClosed_closure.mem_iff_infDist_zero hne.closure).2 h0)
  · rw [not_nonempty_iff_eq_empty] at hne
    refine ⟨1, ?_, ?_⟩
    · rw [hfU, hne]
      simp
    · rw [hfU, hne]
      simp

/-- S000056 has P000068 false. -/
@[pibase_trait]
theorem not_rothbergerSpace : ¬RothbergerSpace SmirnovDeletedSequence :=
  not_rothbergerSpace_of_surjective ⟨ofT, continuous_ofT⟩ fun y ↦ ⟨toT y, rfl⟩


/-- S000056 has P000089 false. -/
@[pibase_trait]
theorem not_fixedPointProperty : ¬FixedPointProperty SmirnovDeletedSequence := by
  rintro ⟨h⟩
  let f : C(SmirnovDeletedSequence, SmirnovDeletedSequence) :=
    ⟨fun x ↦ toT (min (ofT x) 0 - 1),
      continuous_toT_comp ((continuous_ofT.min continuous_const).sub continuous_const) fun x ↦ by
        have := min_le_right (ofT x) 0
        intro h
        linarith⟩
  obtain ⟨x, hx⟩ := h f
  have := congrArg ofT hx
  change min (ofT x) 0 - 1 = ofT x at this
  rcases le_total (ofT x) 0 with h0 | h0
  · rw [min_eq_left h0] at this
    linarith
  · rw [min_eq_right h0] at this
    linarith


/-- S000056 has P000110. -/
@[pibase_trait]
theorem developableSpace : DevelopableSpace SmirnovDeletedSequence := by
  let r : ℕ → ℝ := fun n ↦ (1 / 2) ^ n
  have hr : ∀ n, 0 < r n := fun n ↦ by positivity
  let W : ℕ → ℝ → Set ℝ := fun n y ↦
    if y = 0 then Metric.ball 0 (r n) \ K else Metric.ball y (r n) \ {0}
  have hWsub : ∀ n y, W n y ⊆ Metric.ball y (r n) := fun n y ↦ by
    by_cases hy : y = 0
    · simp only [W, hy, ite_true]
      exact sdiff_subset
    · simp only [W, hy, ite_false]
      exact sdiff_subset
  have hWo : ∀ n y, IsOpen (ofT ⁻¹' W n y) := fun n y ↦ by
    by_cases hy : y = 0
    · simp only [W, hy, ite_true, sdiff_eq]
      exact (Metric.isOpen_ball.preimage continuous_ofT).inter isOpen_preimage_ofT_compl_K
    · simp only [W, hy, ite_false, sdiff_eq]
      exact (Metric.isOpen_ball.inter isOpen_compl_singleton).preimage continuous_ofT
  have hWx : ∀ n y, y ∈ W n y := fun n y ↦ by
    by_cases hy : y = 0
    · simp only [W, hy, ite_true]
      exact ⟨Metric.mem_ball_self (hr n), zero_notMem_K⟩
    · simp only [W, hy, ite_false]
      exact ⟨Metric.mem_ball_self (hr n), hy⟩
  have hW0 : ∀ n y, y ≠ 0 → (0 : ℝ) ∉ W n y := fun n y hy h0 ↦ by
    simp only [W, hy, ite_false] at h0
    exact h0.2 rfl
  refine ⟨fun n ↦ range fun y ↦ ofT ⁻¹' W n y, fun n ↦ ⟨?_, ?_⟩, fun x ↦ ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact hWo n y
  · exact eq_univ_of_forall fun x ↦ mem_sUnion.2 ⟨_, ⟨ofT x, rfl⟩, hWx n (ofT x)⟩
  · have hstar_mem : ∀ n, pointStar x (range fun y ↦ ofT ⁻¹' W n y) ∈ 𝓝 x := fun n ↦ by
      refine IsOpen.mem_nhds (isOpen_sUnion fun U hU ↦ ?_) ⟨_, ⟨⟨ofT x, rfl⟩, hWx n (ofT x)⟩,
        hWx n (ofT x)⟩
      obtain ⟨⟨y, rfl⟩, -⟩ := hU
      exact hWo n y
    refine ⟨fun t ↦ ⟨fun ht ↦ ?_, fun ⟨n, _, h⟩ ↦ mem_of_superset (hstar_mem n) h⟩⟩
    obtain ⟨o, hot, ho, hxo⟩ := mem_nhds_iff.1 ht
    obtain ⟨V, hV, hxV, h1, h2⟩ := isOpen_iff.1 ho x hxo
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV _ hxV
    by_cases hx0 : ofT x = 0
    · rw [hx0] at hball
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨n, trivial, fun p hp ↦ hot ?_⟩
      obtain ⟨U, ⟨⟨y, rfl⟩, hxU⟩, hpU⟩ := hp
      have hy : y = 0 := by
        by_contra hy
        exact hW0 n y hy (hx0 ▸ hxU)
      subst hy
      simp only [W, ite_true] at hpU
      exact h1 (ofT p) (hball (Metric.ball_subset_ball hn.le hpU.1)) hpU.2
    · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨n, trivial, fun p hp ↦ hot ?_⟩
      obtain ⟨U, ⟨⟨y, rfl⟩, hxU⟩, hpU⟩ := hp
      have h3 := hWsub n y hxU
      have h4 := hWsub n y hpU
      rw [Metric.mem_ball] at h3 h4
      refine h2 hx0 (ofT p) (hball ?_)
      rw [Metric.mem_ball]
      calc dist (ofT p) (ofT x) ≤ dist (ofT p) y + dist y (ofT x) := dist_triangle _ _ _
        _ < ε := by
          rw [dist_comm (ofT x) y] at h3
          have : r n < ε / 2 := hn
          linarith

/-- S000056 has P000120. -/
@[pibase_trait]
theorem locallyOrderableSpace : LocallyOrderableSpace SmirnovDeletedSequence := by
  refine ⟨fun x ↦ ?_⟩
  by_cases hx : ofT x = 0
  · refine ⟨ofT ⁻¹' Kᶜ, isOpen_preimage_ofT_compl_K.mem_nhds (by
      rw [mem_preimage, hx]; exact zero_notMem_K), orderableSpace_preimage_compl K K_countable ?_⟩
    intro W hW y hy _
    obtain ⟨V, hV, h1, h2, -⟩ := isOpen_iff.1 hW y hy
    exact ⟨V, hV, h1, fun z hz hzK ↦ h2 z hz hzK⟩
  · refine ⟨ofT ⁻¹' {0}ᶜ, (isOpen_compl_singleton.preimage continuous_ofT).mem_nhds hx,
      orderableSpace_preimage_compl {0} (countable_singleton 0) ?_⟩
    intro W hW y hy hy0
    obtain ⟨V, hV, h1, -, h2⟩ := isOpen_iff.1 hW y hy
    exact ⟨V, hV, h1, fun z hz _ ↦ h2 hy0 z hz⟩

/-- S000056 has P000166. -/
@[pibase_trait]
theorem hasCoarserSeparableMetrizableTopology :
    HasCoarserSeparableMetrizableTopology SmirnovDeletedSequence := by
  refine ⟨⟨TopologicalSpace.induced ofT inferInstance, continuous_iff_le_induced.1 continuous_ofT,
    ?_, ?_⟩⟩
  · let := TopologicalSpace.induced ofT (inferInstance : TopologicalSpace ℝ)
    have hind : Topology.IsInducing ofT := ⟨rfl⟩
    have := hind.secondCountableTopology
    infer_instance
  · let := TopologicalSpace.induced ofT (inferInstance : TopologicalSpace ℝ)
    have hemb : Topology.IsEmbedding ofT := ⟨⟨rfl⟩, WithTopology.ofTopology_injective _⟩
    exact hemb.metrizableSpace


/-- S000056 has P000189. -/
@[pibase_trait]
theorem sigmaConnectedSpace : SigmaConnectedSpace SmirnovDeletedSequence := by
  refine ⟨fun F hF hd hU ↦ ?_⟩
  have : PrepathConnectedSpace ℝ := ⟨fun x y ↦ PathConnectedSpace.joined x y⟩
  have hR : SigmaConnectedSpace ℝ := sigmaConnectedSpace_of_prepathConnectedSpace ℝ
  have side : ∀ s : ℝ, s ≠ 0 → ∃ a, ∀ x : ℝ, toT (s * Real.exp x) ∈ F a := fun s hs ↦ by
    have hc : Continuous fun x : ℝ ↦ toT (s * Real.exp x) :=
      continuous_toT_comp (continuous_const.mul Real.continuous_exp)
        fun x ↦ mul_ne_zero hs (Real.exp_pos x).ne'
    have hsub := hR.subsingleton (fun n ↦ (fun x : ℝ ↦ toT (s * Real.exp x)) ⁻¹' F n)
      (fun n ↦ (hF n).preimage hc)
      (fun i j hij ↦ (hd hij).preimage _)
      (by
        refine eq_univ_of_forall fun x ↦ ?_
        have : toT (s * Real.exp x) ∈ ⋃ n, F n := hU ▸ mem_univ _
        simpa using this)
    obtain ⟨a, ha⟩ : ∃ a, toT (s * Real.exp 0) ∈ F a := by
      have : toT (s * Real.exp 0) ∈ ⋃ n, F n := hU ▸ mem_univ _
      simpa using this
    refine ⟨a, fun x ↦ ?_⟩
    have : toT (s * Real.exp x) ∈ ⋃ n, F n := hU ▸ mem_univ _
    obtain ⟨n, hn⟩ := mem_iUnion.1 this
    have : n = a := hsub ⟨_, hn⟩ ⟨_, ha⟩
    exact this ▸ hn
  obtain ⟨a, ha⟩ := side 1 one_ne_zero
  obtain ⟨b, hb⟩ := side (-1) (by norm_num)
  have hclos : ∀ (c : ℕ) (S : Set ℝ), (∀ y ∈ S, toT y ∈ F c) →
      (∀ V : Set ℝ, IsOpen V → (0 : ℝ) ∈ V → ∃ y ∈ V ∩ S, y ∉ K) → toT 0 ∈ F c := by
    intro c S hS hV
    have : toT 0 ∈ closure (F c) := by
      rw [mem_closure_iff]
      intro o ho h0o
      obtain ⟨V, hV', h0V, h1, -⟩ := isOpen_iff.1 ho _ h0o
      obtain ⟨y, hy, hyK⟩ := hV V hV' h0V
      exact ⟨toT y, h1 y hy.1 hyK, hS y hy.2⟩
    rwa [(hF c).closure_eq] at this
  have hposS : ∀ V : Set ℝ, IsOpen V → (0 : ℝ) ∈ V → ∃ y ∈ V ∩ Ioi 0, y ∉ K := fun V hV h0 ↦
    exists_mem_diff_K (hV.inter isOpen_Ioi) (by
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hV 0 h0
      exact ⟨ε / 2, hb (by simp [abs_of_pos hε]; linarith), by simpa using hε⟩)
  have hnegS : ∀ V : Set ℝ, IsOpen V → (0 : ℝ) ∈ V → ∃ y ∈ V ∩ Iio 0, y ∉ K := fun V hV h0 ↦
    exists_mem_diff_K (hV.inter isOpen_Iio) (by
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hV 0 h0
      exact ⟨-(ε / 2), hb (by simp [abs_of_pos hε]; linarith), by simpa using hε⟩)
  have h0a : toT 0 ∈ F a := hclos a (Ioi 0) (fun y hy ↦ by
    have := ha (Real.log y)
    rwa [one_mul, Real.exp_log hy] at this) hposS
  have h0b : toT 0 ∈ F b := hclos b (Iio 0) (fun y hy ↦ by
    have := hb (Real.log (-y))
    rwa [Real.exp_log (neg_pos.2 hy), neg_one_mul, neg_neg] at this) hnegS
  have hab : b = a := by
    by_contra hne
    exact (hd hne).le_bot ⟨h0b, h0a⟩
  subst hab
  have hall : ∀ x, x ∈ F b := fun x ↦ by
    rcases lt_trichotomy (ofT x) 0 with h | h | h
    · have := hb (Real.log (-ofT x))
      rwa [Real.exp_log (neg_pos.2 h), neg_one_mul, neg_neg] at this
    · exact (WithTopology.ofTopology_injective _ h : x = toT 0) ▸ h0b
    · have := ha (Real.log (ofT x))
      rwa [one_mul, Real.exp_log h] at this
  intro n ⟨x, hx⟩ m ⟨y, hy⟩
  have h1 : n = b := by
    by_contra hne
    exact (hd hne).le_bot ⟨hx, hall x⟩
  have h2 : m = b := by
    by_contra hne
    exact (hd hne).le_bot ⟨hy, hall y⟩
  rw [h1, h2]

/-- S000056 has P000205. -/
@[pibase_trait]
theorem cutPointSpace : CutPointSpace SmirnovDeletedSequence := by
  have : SigmaConnectedSpace SmirnovDeletedSequence := sigmaConnectedSpace
  refine @CutPointSpace.mk _ _ (preconnectedSpace_of_sigmaConnectedSpace _) ⟨toT 0⟩ fun p hp ↦ ?_
  have := hp (ofT ⁻¹' Iio (ofT p)) (ofT ⁻¹' Ioi (ofT p))
    (isOpen_Iio.preimage continuous_ofT) (isOpen_Ioi.preimage continuous_ofT)
    (fun x hx ↦ ?_) ⟨toT (ofT p - 1), fun h ↦ ?_, by simp⟩ ⟨toT (ofT p + 1), fun h ↦ ?_, by simp⟩
  · obtain ⟨x, -, hx1, hx2⟩ := this
    exact lt_asymm hx1 hx2
  · have : ofT x ≠ ofT p := fun h ↦ hx (WithTopology.ofTopology_injective _ h)
    exact this.lt_or_gt
  · have := congrArg ofT (mem_singleton_iff.1 h)
    change ofT p - 1 = ofT p at this
    linarith
  · have := congrArg ofT (mem_singleton_iff.1 h)
    change ofT p + 1 = ofT p at this
    linarith

/-- S000056 has P000206. -/
@[pibase_trait]
theorem stronglyChoquetSpace : StronglyChoquetSpace SmirnovDeletedSequence := by
  classical
  let good : ℝ → Set ℝ → ℝ → Prop := fun a S r ↦
    0 < r ∧ r ≤ |a| / 2 ∧ Metric.closedBall a r ⊆ S
  let rad : ℝ → Set ℝ → ℝ := fun a S ↦ if H : ∃ r, good a S r then H.choose else 1
  have hrad : ∀ a S, (∃ r, good a S r) → good a S (rad a S) := fun a S H ↦ by
    simp only [rad, H, ↓reduceDIte]
    exact H.choose_spec
  have hex : ∀ (x : SmirnovDeletedSequence) (U : Set SmirnovDeletedSequence), IsOpen U → x ∈ U →
      ofT x ≠ 0 → ∃ r, good (ofT x) (toT ⁻¹' U) r := fun x U hU hx hx0 ↦ by
    obtain ⟨V, hV, hxV, -, h2⟩ := isOpen_iff.1 hU x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV _ hxV
    have ha : 0 < |ofT x| / 2 := by positivity
    refine ⟨min (ε / 2) (|ofT x| / 2), lt_min (half_pos hε) ha, min_le_right _ _,
      fun y hy ↦ h2 hx0 y (hball ?_)⟩
    exact Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)) hy
  let σ : (n : ℕ) → (Fin (n + 1) → SmirnovDeletedSequence × Set SmirnovDeletedSequence) →
      Set SmirnovDeletedSequence := fun n h ↦
    if ofT (h (Fin.last n)).1 = 0 then (h (Fin.last n)).2 else
      ofT ⁻¹' Metric.ball (ofT (h (Fin.last n)).1)
        (rad (ofT (h (Fin.last n)).1) (toT ⁻¹' (h (Fin.last n)).2))
  have hσ1 : ∀ n h, IsOpen (h (Fin.last n)).2 → (h (Fin.last n)).1 ∈ (h (Fin.last n)).2 →
      IsOpen (σ n h) ∧ (h (Fin.last n)).1 ∈ σ n h ∧ σ n h ⊆ (h (Fin.last n)).2 := by
    intro n h hU hx
    by_cases h0 : ofT (h (Fin.last n)).1 = 0
    · simp only [σ, h0, ite_true]
      exact ⟨hU, hx, subset_rfl⟩
    · simp only [σ, h0, ite_false]
      have hg := hrad _ _ (hex _ _ hU hx h0)
      refine ⟨Metric.isOpen_ball.preimage continuous_ofT, ?_, fun p hp ↦ ?_⟩
      · exact Metric.mem_ball_self hg.1
      · exact hg.2.2 (Metric.ball_subset_closedBall hp)
  refine ⟨⟨σ, hσ1, fun m hm hsub ↦ ?_⟩⟩
  have hanti : ∀ n, (m (n + 1)).2 ⊆ (m n).2 := fun n ↦ by
    have := (hσ1 n (fun i ↦ m i) (by simpa using (hm n).1) (by simpa using (hm n).2)).2.2
    simp only [Fin.val_last] at this
    exact (hsub n).trans this
  have hanti' : ∀ i n, (m (n + i)).2 ⊆ (m n).2 := fun i n ↦ by
    induction i with
    | zero => exact subset_rfl
    | succ i ih => exact (hanti (n + i)).trans ih
  by_cases hall : ∀ n, ofT (m n).1 = 0
  · refine ⟨toT 0, mem_iInter.2 fun n ↦ ?_⟩
    have : (m n).1 = toT 0 := WithTopology.ofTopology_injective _ (hall n)
    exact this ▸ (hm n).2
  push Not at hall
  obtain ⟨k, hk⟩ := hall
  set a : ℕ → ℝ := fun n ↦ ofT (m n).1 with ha
  set r : ℕ → ℝ := fun n ↦ rad (a n) (toT ⁻¹' (m n).2) with hr
  have hstep : ∀ n, a n ≠ 0 → (m (n + 1)).2 ⊆ ofT ⁻¹' Metric.ball (a n) (r n) := fun n hn ↦ by
    have := hsub n
    have hn' : ofT (m n).1 ≠ 0 := hn
    simp only [σ, Fin.val_last, hn', ↓reduceIte] at this
    exact this
  have hne : ∀ i, a (k + i) ≠ 0 := fun i ↦ by
    induction i with
    | zero => exact hk
    | succ i ih =>
      intro h0
      have hg := hrad _ _ (hex (m (k + i)).1 (m (k + i)).2 (hm _).1 (hm _).2 ih)
      have h1 := hstep (k + i) ih ((hm (k + i + 1)).2)
      change dist (a (k + i + 1)) (a (k + i)) < r (k + i) at h1
      have h0' : a (k + i + 1) = 0 := h0
      rw [h0', Real.dist_eq, zero_sub, abs_neg] at h1
      have h2 : r (k + i) ≤ |a (k + i)| / 2 := hg.2.1
      have h3 : 0 < |a (k + i)| := abs_pos.2 ih
      linarith
  have hgood : ∀ i, good (a (k + i)) (toT ⁻¹' (m (k + i)).2) (r (k + i)) := fun i ↦
    hrad _ _ (hex (m (k + i)).1 (m (k + i)).2 (hm _).1 (hm _).2 (hne i))
  have hnest : ∀ i, Metric.closedBall (a (k + (i + 1))) (r (k + (i + 1))) ⊆
      Metric.closedBall (a (k + i)) (r (k + i)) := fun i y hy ↦ by
    have h1 := (hgood (i + 1)).2.2 hy
    have h2 := hstep (k + i) (hne i) h1
    exact Metric.ball_subset_closedBall h2
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i ↦ Metric.closedBall (a (k + i)) (r (k + i))) hnest
    (fun i ↦ ⟨a (k + i), Metric.mem_closedBall_self (hgood i).1.le⟩)
    (isCompact_closedBall _ _) fun i ↦ Metric.isClosed_closedBall
  refine ⟨toT y, mem_iInter.2 fun n ↦ ?_⟩
  have hy' := mem_iInter.1 hy n
  exact hanti' k n (by rw [Nat.add_comm]; exact (hgood n).2.2 hy')

end PiBase.SmirnovDeletedSequence
