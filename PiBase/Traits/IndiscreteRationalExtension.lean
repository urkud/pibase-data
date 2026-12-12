module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.CutPointSpace
public import PiBase.Properties.SigmaConnectedSpace
public import PiBase.Properties.HasCoarserSeparableMetrizableTopology
public import PiBase.Properties.LocallyPseudoMetrizableSpace
public import PiBase.Properties.DevelopableSpace
public import PiBase.Properties.FixedPointProperty
public import PiBase.Properties.HomogeneousSpace
public import PiBase.Properties.MengerSpace
public import PiBase.Properties.MeagerSpace
public import PiBase.Properties.TotallyPathDisconnectedSpace
public import PiBase.Properties.BiconnectedSpace
public import PiBase.Properties.PseudocompactSpace
public import PiBase.Properties.SemiregularSpace
public import PiBase.Spaces.IndiscreteRationalExtension
public import PiBase.Lemmas.RealExtension
public import PiBase.Lemmas.Rothberger
public import PiBase.Lemmas.RealCountable
public import PiBase.Properties.DevelopableSpace

/-!
# Traits of `IndiscreteRationalExtension` (S000058)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.IndiscreteRationalExtension

/-- The set of rational numbers, as a subset of `ℝ`. -/
abbrev D : Set ℝ := {x : ℝ | IsRatReal x}

lemma dense_D : Dense D := Rat.denseRange_cast

lemma dense_Dc : Dense Dᶜ := by
  have : Dᶜ = {x : ℝ | Irrational x} := by
    ext x
    simp [D, IsRatReal, Irrational]
  rw [this]
  exact dense_irrational

open ExtReal in
lemma isClosed_singleton' (x : ExtReal D) : IsClosed ({x} : Set (ExtReal D)) := by
  have := (isClosed_singleton (x := r x)).preimage (continuous_r (D := D))
  convert this using 1
  ext y
  simp [r_injective.eq_iff]

open ExtReal in
lemma isClosed_compl_D : IsClosed (r ⁻¹' Dᶜ : Set (ExtReal D)) :=
  isOpen_preimage_r_D.isClosed_compl

open ExtReal in
lemma meager : MeagerSpace (ExtReal D) := by
  refine ⟨?_⟩
  rw [isMeagre_iff_countable_union_isNowhereDense]
  refine ⟨insert (r ⁻¹' Dᶜ) (range fun q : ℚ ↦ ({mk (q : ℝ)} : Set (ExtReal D))), ?_,
    (countable_range _).insert _, fun x _ ↦ ?_⟩
  · rintro t (rfl | ⟨q, rfl⟩)
    · rw [isClosed_compl_D.isNowhereDense_iff, ← Set.not_nonempty_iff_eq_empty]
      rintro ⟨y, hy⟩
      have hyD : y ∈ r ⁻¹' Dᶜ := interior_subset hy
      obtain ⟨V, hV, hyV, -, hVs⟩ := exists_isOpen_of_mem_isOpen isOpen_interior hy
      obtain ⟨d, hd, hdD⟩ := dense_D.inter_open_nonempty V hV ⟨_, hyV⟩
      exact (interior_subset (hVs hyD hd)) hdD
    · rw [(isClosed_singleton' _).isNowhereDense_iff, ← Set.not_nonempty_iff_eq_empty]
      rintro ⟨y, hy⟩
      obtain ⟨z, hz, hzy⟩ := exists_mem_ne dense_D isOpen_interior hy
      exact hzy ((interior_subset hz).trans (interior_subset hy).symm)
  · by_cases hx : r x ∈ D
    · obtain ⟨q, hq⟩ := hx
      exact ⟨_, Or.inr ⟨q, rfl⟩, show x = mk (q : ℝ) from r_injective hq.symm⟩
    · exact ⟨_, Or.inl rfl, hx⟩

lemma not_locallyPseudoMetrizableSpace' : ¬LocallyPseudoMetrizableSpace (ExtReal D) := by
  rintro ⟨h⟩
  obtain ⟨z, hz⟩ := dense_Dc.nonempty
  obtain ⟨U, hU, hmet⟩ := h (ExtReal.mk z)
  letI := pseudoMetrizableSpacePseudoMetric U
  exact ExtReal.not_regularSpace_nhds dense_D dense_Dc (x := ExtReal.mk z) hz hU inferInstance

open ExtReal in
lemma not_sigmaConnectedSpace' : ¬SigmaConnectedSpace (ExtReal D) := by
  rintro ⟨h⟩
  let e : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  let F : ℕ → Set (ExtReal D) := fun n ↦ Nat.casesOn n (r ⁻¹' Dᶜ) fun m ↦ {mk (e m : ℝ)}
  have hF0 : ∀ x, x ∈ F 0 ↔ r x ∉ D := fun _ ↦ Iff.rfl
  have hFs : ∀ m x, x ∈ F (m + 1) ↔ x = mk (e m : ℝ) := fun _ _ ↦ Iff.rfl
  have hcl : ∀ n, IsClosed (F n) := by
    rintro (_ | m)
    · exact isClosed_compl_D
    · exact isClosed_singleton' _
  have hdisj : Pairwise fun i j ↦ Disjoint (F i) (F j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    cases i with
    | zero =>
      cases j with
      | zero => exact hij rfl
      | succ j =>
        rw [hF0] at hxi
        rw [hFs] at hxj
        exact hxi (by rw [hxj]; exact ⟨e j, rfl⟩)
    | succ i =>
      cases j with
      | zero =>
        rw [hF0] at hxj
        rw [hFs] at hxi
        exact hxj (by rw [hxi]; exact ⟨e i, rfl⟩)
      | succ j =>
        rw [hFs] at hxi hxj
        have := e.injective (Rat.cast_injective (α := ℝ) (mk_injective (hxi.symm.trans hxj)))
        exact hij (by rw [this])
  have hcov : ⋃ n, F n = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    by_cases hx : r x ∈ D
    · obtain ⟨q, hq⟩ := hx
      refine mem_iUnion.2 ⟨e.symm q + 1, (hFs _ _).2 ?_⟩
      rw [Equiv.apply_symm_apply]
      exact r_injective hq.symm
    · exact mem_iUnion.2 ⟨0, hx⟩
  have hsub := h F hcl hdisj hcov
  obtain ⟨z, hz⟩ := dense_Dc.nonempty
  exact absurd (hsub (show 0 ∈ {n | (F n).Nonempty} from ⟨mk z, hz⟩)
    (show 1 ∈ {n | (F n).Nonempty} from ⟨mk (e 0 : ℝ), (hFs 0 _).2 rfl⟩)) (by norm_num)

open ExtReal in
lemma cutPointSpace' : CutPointSpace (ExtReal D) := by
  have := preconnectedSpace (D := D) dense_D
  refine ⟨⟨mk 0⟩, fun p hp ↦ ?_⟩
  obtain ⟨t, -, ht1, ht2⟩ := hp (r ⁻¹' Iio (r p)) (r ⁻¹' Ioi (r p)) (isOpen_preimage_r isOpen_Iio)
    (isOpen_preimage_r isOpen_Ioi)
    (fun x hx ↦ by
      rcases lt_trichotomy (r x) (r p) with h | h | h
      · exact .inl h
      · exact absurd (r_injective h) hx
      · exact .inr h)
    ⟨mk (r p - 1), fun h ↦ by simpa using congrArg r h,
      show r p - 1 < r p by linarith⟩
    ⟨mk (r p + 1), fun h ↦ by simpa using congrArg r h,
      show r p < r p + 1 by linarith⟩
  exact lt_asymm ht1 ht2

open ExtReal in
lemma not_homogeneousSpace' : ¬HomogeneousSpace (ExtReal D) := by
  rintro ⟨h⟩
  obtain ⟨φ, hφ⟩ := h (mk 0) (mk (Real.sqrt 2))
  have hDc : D.Countable := countable_range _
  have hN : (r ⁻¹' D : Set (ExtReal D)).Countable :=
    hDc.preimage_of_injOn r_injective.injOn
  have hopen : IsOpen (φ '' (r ⁻¹' D : Set (ExtReal D))) :=
    φ.isOpenMap _ isOpen_preimage_r_D
  have hmem : mk (Real.sqrt 2) ∈ φ '' (r ⁻¹' D : Set (ExtReal D)) :=
    ⟨mk 0, ⟨(0 : ℚ), by simp⟩, hφ⟩
  obtain ⟨V, hV, hxV, -, hVs⟩ := exists_isOpen_of_mem_isOpen hopen hmem
  have hirr : ¬ (Real.sqrt 2) ∈ D := by
    rintro ⟨q, hq⟩
    exact (irrational_sqrt_two) ⟨q, hq⟩
  obtain ⟨y, hyV, hy⟩ := exists_mem_isOpen_diff_of_countable hV ⟨_, hxV⟩
    ((hN.image φ).image r)
  exact hy ⟨_, hVs hirr hyV, rfl⟩

open ExtReal in
lemma continuous_add_one :
    Continuous (fun x : ExtReal D ↦ (mk (r x + 1) : ExtReal D)) := by
  rw [continuous_def]
  intro s hs
  rw [ExtReal.isOpen_iff] at hs ⊢
  have hc : Continuous[extTop D, extTop D] (fun t : ℝ ↦ t + 1) := by
    rw [continuous_generateFrom_iff]
    rintro s ⟨V, hV, rfl | rfl⟩
    · exact isOpen_extTop_of_isOpen (hV.preimage (continuous_id.add continuous_const))
    · have : (fun t : ℝ ↦ t + 1) ⁻¹' (V ∩ D) = (fun t : ℝ ↦ t + 1) ⁻¹' V ∩ D := by
        ext t
        simp only [mem_preimage, mem_inter_iff, and_congr_right_iff]
        rintro -
        constructor
        · rintro ⟨q, hq⟩
          exact ⟨q - 1, by push_cast; linarith⟩
        · rintro ⟨q, hq⟩
          exact ⟨q + 1, by push_cast; linarith⟩
      rw [this]
      exact isOpen_extTop_inter (hV.preimage (continuous_id.add continuous_const))
  exact (@continuous_def ℝ ℝ (extTop D) (extTop D) _).1 hc _ hs

open ExtReal in
lemma not_fixedPointProperty' : ¬FixedPointProperty (ExtReal D) := by
  rintro ⟨h⟩
  obtain ⟨x, hx⟩ := h ⟨_, continuous_add_one⟩
  have := congrArg r hx
  simp at this

example : IndiscreteRationalExtension = ExtReal D := rfl

open ExtReal in
lemma developableSpace' : DevelopableSpace (ExtReal D) := by
  let e : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  let F : ℕ → Set ℝ := fun n ↦ (fun j : ℕ ↦ ((e j : ℚ) : ℝ)) '' Iic n
  have hF : ∀ n, IsClosed (F n) := fun n ↦ ((finite_Iic n).image _).isClosed
  have hFD : ∀ n, F n ⊆ D := by
    rintro n _ ⟨j, -, rfl⟩
    exact ⟨e j, rfl⟩
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ : ∀ n, 0 < δ n := fun n ↦ by positivity
  let 𝒰 : ℕ → Set (Set (ExtReal D)) := fun n ↦
    {S | ∃ V : Set ℝ, IsOpen V ∧ Disjoint V (F n) ∧ (∃ y, V ⊆ Metric.ball y (δ n)) ∧
      S = r ⁻¹' V} ∪ {S | ∃ y : ℝ, S = r ⁻¹' (Metric.ball y (δ n) ∩ D)}
  have hopen : ∀ n, ∀ S ∈ 𝒰 n, IsOpen S := by
    rintro n S (⟨V, hV, -, -, rfl⟩ | ⟨y, rfl⟩)
    · exact isOpen_preimage_r hV
    · exact isOpen_preimage_r_inter Metric.isOpen_ball
  have hcov : ∀ n x, ∃ S ∈ 𝒰 n, x ∈ S := by
    intro n x
    by_cases hx : r x ∈ D
    · exact ⟨_, .inr ⟨r x, rfl⟩, Metric.mem_ball_self (hδ n), hx⟩
    · have hxF : r x ∉ F n := fun h ↦ hx (hFD n h)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hF n).isOpen_compl _ hxF
      refine ⟨_, .inl ⟨Metric.ball (r x) (min ε (δ n)), Metric.isOpen_ball, ?_,
        ⟨r x, Metric.ball_subset_ball (min_le_right _ _)⟩, rfl⟩,
        Metric.mem_ball_self (lt_min hε (hδ n))⟩
      rw [Set.disjoint_right]
      exact fun z hz hz' ↦ hball (Metric.ball_subset_ball (min_le_left _ _) hz') hz
  have hstar : ∀ n x, pointStar x (𝒰 n) ∈ 𝓝 x := by
    intro n x
    obtain ⟨S, hS, hxS⟩ := hcov n x
    exact mem_of_superset ((hopen n S hS).mem_nhds hxS)
      (fun z hz ↦ ⟨S, ⟨hS, hxS⟩, hz⟩)
  refine ⟨𝒰, fun n ↦ ⟨hopen n, ?_⟩, fun x ↦ ⟨fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩⟩
  · refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨S, hS, hxS⟩ := hcov n x
    exact ⟨S, hS, hxS⟩
  · obtain ⟨O, hOs, hOo, hxO⟩ := mem_nhds_iff.1 hs
    obtain ⟨V, hV, hxV, hVO, hVO'⟩ := exists_isOpen_of_mem_isOpen hOo hxO
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV _ hxV
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    have hδle : ∀ N, n ≤ N → δ N < ε / 2 := fun N hN ↦ by
      refine lt_of_le_of_lt ?_ hn
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hN 1)
    have hd : ∀ N, n ≤ N → ∀ y b : ℝ, r x ∈ Metric.ball y (δ N) → b ∈ Metric.ball y (δ N) →
        b ∈ V := fun N hN y b ha hb ↦ by
      apply hball
      rw [Metric.mem_ball] at ha hb ⊢
      have := hδle N hN
      calc dist b (r x) ≤ dist b y + dist (r x) y := by
            rw [dist_comm (r x) y]; exact dist_triangle _ _ _
        _ < ε := by linarith
    by_cases hx : r x ∈ D
    · obtain ⟨q, hq⟩ := hx
      refine ⟨max n (e.symm q), trivial, ?_⟩
      rintro z ⟨S, ⟨hS, hxS⟩, hzS⟩
      rcases hS with ⟨V', -, hdisj, ⟨y, hy⟩, rfl⟩ | ⟨y, rfl⟩
      · exfalso
        exact Set.disjoint_left.1 hdisj hxS ⟨e.symm q, show e.symm q ≤ _ from le_max_right _ _, by
          show ((e (e.symm q) : ℚ) : ℝ) = _
          rw [Equiv.apply_symm_apply]; exact hq⟩
      · exact hOs (hVO ⟨hd _ (le_max_left _ _) y _ hxS.1 hzS.1, hzS.2⟩)
    · refine ⟨n, trivial, ?_⟩
      rintro z ⟨S, ⟨hS, hxS⟩, hzS⟩
      rcases hS with ⟨V', -, -, ⟨y, hy⟩, rfl⟩ | ⟨y, rfl⟩
      · exact hOs (hVO' hx (show r z ∈ V from hd _ le_rfl y _ (hy hxS) (hy hzS)))
      · exact absurd hxS.2 hx
  · rintro ⟨n, -, hn⟩
    exact mem_of_superset (hstar n x) hn


/-- S000058 has P000010 false. -/
@[pibase_trait]
theorem not_semiregularSpace : ¬SemiregularSpace IndiscreteRationalExtension := by
  exact ExtReal.not_semiregularSpace dense_D dense_Dc

/-- S000058 has P000022 false. -/
@[pibase_trait]
theorem not_pseudocompactSpace : ¬PseudocompactSpace IndiscreteRationalExtension := by
  exact ExtReal.not_pseudocompactSpace (D := D)

/-- S000058 has P000027. -/
@[pibase_trait]
theorem secondCountableTopology : SecondCountableTopology IndiscreteRationalExtension := by
  exact ExtReal.secondCountableTopology (D := D)

/-- S000058 has P000041 false. -/
@[pibase_trait]
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace IndiscreteRationalExtension := by
  exact ExtReal.not_locallyConnectedSpace dense_D dense_Dc

/-- S000058 has P000044 false. -/
@[pibase_trait]
theorem not_biconnectedSpace : ¬BiconnectedSpace IndiscreteRationalExtension := by
  exact ExtReal.not_biconnectedSpace dense_D

/-- S000058 has P000046. -/
@[pibase_trait]
theorem totallyPathDisconnectedSpace :
    TotallyPathDisconnectedSpace IndiscreteRationalExtension := by
  exact ExtReal.totallyPathDisconnectedSpace dense_D dense_Dc

/-- S000058 has P000056. -/
@[pibase_trait]
theorem meagerSpace : MeagerSpace IndiscreteRationalExtension := by
  exact meager

/-- S000058 has P000086 false. -/
@[pibase_trait]
theorem not_homogeneousSpace : ¬HomogeneousSpace IndiscreteRationalExtension := by
  exact not_homogeneousSpace'

/-- S000058 has P000089 false. -/
@[pibase_trait]
theorem not_fixedPointProperty : ¬FixedPointProperty IndiscreteRationalExtension := by
  exact not_fixedPointProperty'

/-- S000058 has P000110. -/
@[pibase_trait]
theorem developableSpace : DevelopableSpace IndiscreteRationalExtension := by
  exact developableSpace'

/-- S000058 has P000144 false. -/
@[pibase_trait]
theorem not_locallyPseudoMetrizableSpace :
    ¬LocallyPseudoMetrizableSpace IndiscreteRationalExtension := by
  exact not_locallyPseudoMetrizableSpace'

/-- S000058 has P000166. -/
@[pibase_trait]
theorem hasCoarserSeparableMetrizableTopology :
    HasCoarserSeparableMetrizableTopology IndiscreteRationalExtension := by
  exact ExtReal.hasCoarserSeparableMetrizableTopology (D := D)

/-- S000058 has P000189 false. -/
@[pibase_trait]
theorem not_sigmaConnectedSpace : ¬SigmaConnectedSpace IndiscreteRationalExtension := by
  exact not_sigmaConnectedSpace'

/-- S000058 has P000205. -/
@[pibase_trait]
theorem cutPointSpace : CutPointSpace IndiscreteRationalExtension := by
  exact cutPointSpace'

end PiBase.IndiscreteRationalExtension
