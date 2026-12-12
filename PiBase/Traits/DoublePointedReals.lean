module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.HasGroupTopology
public import PiBase.Properties.RothbergerSpace
public import PiBase.Properties.CardinalityEqContinuum
public import PiBase.Properties.LocallyInjectivelyPathConnectedSpace
public import PiBase.Properties.InjectivelyPathConnectedSpace
public import PiBase.Properties.LocallyRelativelyCompactSpace
public import PiBase.Properties.PseudocompactSpace
public import PiBase.Spaces.DoublePointedReals

/-!
# Traits of `DoublePointedReals` (S000054)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.DoublePointedReals

/-- S000054 has P000011. -/
@[pibase_trait]
theorem regularSpace : RegularSpace DoublePointedReals :=
  inferInstance

/-- S000054 has P000027. -/
@[pibase_trait]
theorem secondCountableTopology : SecondCountableTopology DoublePointedReals :=
  inferInstance

/-- S000054 has P000199. -/
@[pibase_trait]
theorem contractibleSpace : ContractibleSpace DoublePointedReals :=
  inferInstance

local notation "DP" => DoublePointedReals

/-- The copy of a real number `r` with second coordinate `i`. -/
def pt (r : ℝ) (i : Fin 2) : DP := (r, WithTopology.toTopology _ i)

/-- Two distinct points of `DP` whose first coordinates lie in an open order-connected set `U`
are joined by an injective path staying in `U`. -/
theorem exists_injective_path {U : Set ℝ} (hU : IsOpen U) (hc : U.OrdConnected) {x y : DP}
    (hxy : x ≠ y) (hx : x.1 ∈ U) (hy : y.1 ∈ U) :
    ∃ γ : Path x y, Function.Injective γ ∧ ∀ t, (γ t).1 ∈ U := by
  classical
  obtain ⟨r, i⟩ := x
  obtain ⟨s, j⟩ := y
  dsimp only at hx hy
  by_cases hrs : r = s
  · subst hrs
    have hij : i ≠ j := fun h ↦ hxy (by rw [h])
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU r hx
    let f : unitInterval → ℝ := fun t ↦ r + ε * ((t : ℝ) * (1 - t))
    let g : unitInterval → IndiscreteTwoPoint := fun t ↦ if (t : ℝ) ≤ 1 / 2 then i else j
    refine ⟨⟨⟨fun t ↦ (f t, g t), ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · exact (by fun_prop : Continuous f).prodMk continuous_of_indiscreteTopology
    · norm_num [f, g]
    · norm_num [f, g]
    · intro a b hab
      change (f a, g a) = (f b, g b) at hab
      simp only [Prod.mk.injEq, f, g] at hab
      obtain ⟨h1, h2⟩ := hab
      have ha := a.2; have hb := b.2
      simp only [unitInterval, mem_Icc] at ha hb
      have h1' : ((a : ℝ) - b) * (1 - a - b) = 0 := by
        have := mul_left_cancel₀ hε.ne' (add_left_cancel h1); nlinarith
      rcases mul_eq_zero.1 h1' with h | h
      · exact Subtype.ext (by linarith)
      · split_ifs at h2 with h3 h4 h4
        · exact Subtype.ext (by linarith)
        · exact absurd h2 hij
        · exact absurd h2.symm hij
        · exfalso; linarith
    · intro t
      apply hεU
      change f t ∈ _
      have ht := t.2
      simp only [unitInterval, mem_Icc] at ht
      rw [Metric.mem_ball, Real.dist_eq]
      simp only [f, add_sub_cancel_left]
      have h0 : 0 ≤ (t : ℝ) * (1 - t) := mul_nonneg ht.1 (by linarith)
      have h1 : (t : ℝ) * (1 - t) < 1 := by nlinarith
      rw [abs_of_nonneg (mul_nonneg hε.le h0)]
      nlinarith [mul_lt_mul_of_pos_left h1 hε]
  · let f : unitInterval → ℝ := fun t ↦ r + (t : ℝ) * (s - r)
    let g : unitInterval → IndiscreteTwoPoint := fun t ↦ if (t : ℝ) = 1 then j else i
    refine ⟨⟨⟨fun t ↦ (f t, g t), ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · exact (by fun_prop : Continuous f).prodMk continuous_of_indiscreteTopology
    · norm_num [f, g]
    · norm_num [f, g]
    · intro a b hab
      change (f a, g a) = (f b, g b) at hab
      simp only [Prod.mk.injEq, f, g] at hab
      have : ((a : ℝ) - b) * (s - r) = 0 := by linarith [hab.1]
      rcases mul_eq_zero.1 this with h | h
      · exact Subtype.ext (by linarith)
      · exact absurd (by linarith) hrs
    · intro t
      have ht := t.2
      simp only [unitInterval, mem_Icc] at ht
      change f t ∈ U
      rcases le_total r s with h | h
      · exact hc.out hx hy ⟨by simp only [f]; nlinarith, by simp only [f]; nlinarith⟩
      · exact hc.out hy hx ⟨by simp only [f]; nlinarith, by simp only [f]; nlinarith⟩

/-- Preimages of open order-connected sets of `ℝ` are injectively path connected. -/
theorem injectivelyPathConnectedSpace_preimage {U : Set ℝ} (hU : IsOpen U)
    (hc : U.OrdConnected) : InjectivelyPathConnectedSpace (Prod.fst ⁻¹' U : Set DP) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨γ, hγ, hU'⟩ := exists_injective_path hU hc (Subtype.coe_injective.ne hxy) x.2 y.2
  refine ⟨⟨⟨fun t ↦ ⟨γ t, hU' t⟩, γ.continuous.subtype_mk _⟩, ?_, ?_⟩, ?_⟩
  · exact Subtype.ext γ.source
  · exact Subtype.ext γ.target
  · intro a b h
    exact hγ (congrArg Subtype.val h)

/-- S000054 has P000002 false. -/
@[pibase_trait]
theorem not_t1Space : ¬T1Space DoublePointedReals := by
  intro _
  have h : Inseparable (pt 0 0) (pt 0 1) :=
    Inseparable.rfl.prod (Inseparable.all _ _)
  have := congrArg Prod.snd h.eq
  simp only [pt, WithTopology.toTopology_inj] at this
  exact absurd this (by decide)

/-- S000054 has P000022 false. -/
@[pibase_trait]
theorem not_pseudocompactSpace : ¬PseudocompactSpace DoublePointedReals := by
  rintro ⟨h⟩
  obtain ⟨C, hC⟩ := h ⟨Prod.fst, continuous_fst⟩
  have h1 := hC (pt (|C| + 1) 0)
  simp only [ContinuousMap.coe_mk, pt] at h1
  have := le_abs_self C
  rw [abs_of_pos (by positivity)] at h1
  linarith

/-- S000054 has P000024. -/
@[pibase_trait]
theorem locallyRelativelyCompactSpace : LocallyRelativelyCompactSpace DoublePointedReals := by
  refine ⟨fun x ↦ ⟨fun t ↦ ⟨fun ht ↦ ?_, fun ⟨s, ⟨hs, _⟩, hst⟩ ↦ mem_of_superset hs hst⟩⟩⟩
  rw [nhds_prod_eq, IndiscreteTopology.nhds_eq (α := IndiscreteTwoPoint), prod_top] at ht
  obtain ⟨u, hu, hut⟩ := mem_comap.1 ht
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu
  refine ⟨Metric.closedBall x.1 (ε / 2) ×ˢ univ, ⟨?_, ?_⟩, ?_⟩
  · rw [nhds_prod_eq, IndiscreteTopology.nhds_eq (α := IndiscreteTwoPoint), prod_top]
    exact mem_comap.2 ⟨_, Metric.closedBall_mem_nhds x.1 (by positivity : (0 : ℝ) < ε / 2),
      fun p hp ↦ ⟨hp, trivial⟩⟩
  · rw [(Metric.isClosed_closedBall.prod isClosed_univ).closure_eq]
    exact (isCompact_closedBall _ _).prod isCompact_univ
  · rintro ⟨a, b⟩ ⟨ha, -⟩
    exact hut (hεu (Metric.closedBall_subset_ball (by linarith) ha))

/-- S000054 has P000038. -/
@[pibase_trait]
theorem injectivelyPathConnectedSpace : InjectivelyPathConnectedSpace DoublePointedReals := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨γ, hγ, -⟩ := exists_injective_path isOpen_univ ordConnected_univ hxy trivial trivial
  exact ⟨γ, hγ⟩

/-- S000054 has P000043. -/
@[pibase_trait]
theorem locallyInjectivelyPathConnectedSpace :
    LocallyInjectivelyPathConnectedSpace DoublePointedReals := by
  refine ⟨isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) fun a u hau hu ↦ ?_⟩
  have := hu.mem_nhds hau
  rw [nhds_prod_eq, IndiscreteTopology.nhds_eq (α := IndiscreteTwoPoint), prod_top] at this
  obtain ⟨v, hv, hvu⟩ := mem_comap.1 this
  obtain ⟨ε, hε, hεv⟩ := Metric.mem_nhds_iff.1 hv
  refine ⟨Prod.fst ⁻¹' Metric.ball a.1 ε, ⟨Metric.isOpen_ball.preimage continuous_fst, ?_⟩,
    Metric.mem_ball_self hε, fun p hp ↦ hvu (hεv hp)⟩
  refine injectivelyPathConnectedSpace_preimage Metric.isOpen_ball ?_
  rw [Real.ball_eq_Ioo]
  exact ordConnected_Ioo

/-- S000054 has P000065. -/
@[pibase_trait]
theorem cardinalityEqContinuum : CardinalityEqContinuum DoublePointedReals := by
  refine ⟨?_⟩
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_real,
    Cardinal.mk_congr (WithTopology.equiv (Fin 2) ⊤), Cardinal.mk_fintype, Fintype.card_fin]
  exact Cardinal.mul_eq_left Cardinal.aleph0_le_continuum
    (by exact_mod_cast (Cardinal.nat_lt_continuum 2).le) (by simp)

/-- S000054 has P000068 false. -/
@[pibase_trait]
theorem not_rothbergerSpace : ¬RothbergerSpace DoublePointedReals := by
  rintro ⟨h⟩
  let 𝒰 : ℕ → Set (Set DP) := fun n ↦
    range fun a : ℝ ↦ Prod.fst ⁻¹' Ioo a (a + (1 / 2) ^ n)
  obtain ⟨𝒱, h𝒱, hcov⟩ := h 𝒰 fun n ↦ by
    have hpos := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n
    refine ⟨?_, eq_univ_of_forall fun p ↦ ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact isOpen_Ioo.preimage continuous_fst
    · exact mem_sUnion.2 ⟨_, ⟨p.1 - (1 / 2) ^ n / 2, rfl⟩,
        ⟨by linarith, by linarith⟩⟩
  have : ∀ n, ∃ a : ℝ, ⋃₀ 𝒱 n ⊆ Prod.fst ⁻¹' Ioo a (a + (1 / 2) ^ n) := fun n ↦ by
    rcases (h𝒱 n).2.eq_empty_or_singleton with he | ⟨U, hU⟩
    · exact ⟨0, by simp [he]⟩
    · obtain ⟨a, ha⟩ := (h𝒱 n).1 (hU ▸ mem_singleton U)
      exact ⟨a, by simp [hU, ← ha]⟩
  choose a ha using this
  have hsub : (univ : Set ℝ) ⊆ ⋃ n, Ioo (a n) (a n + (1 / 2) ^ n) := fun r _ ↦ by
    have := hcov.2 ▸ mem_univ (pt r 0)
    obtain ⟨U, hU, hpU⟩ := mem_sUnion.1 this
    obtain ⟨n, hn⟩ := mem_iUnion.1 hU
    exact mem_iUnion.2 ⟨n, ha n (mem_sUnion_of_mem hpU hn)⟩
  have := (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_iUnion_le
    (μ := MeasureTheory.volume) _)
  simp only [Real.volume_Ioo, add_sub_cancel_left, Real.volume_univ] at this
  have h2 : ∑' n : ℕ, ENNReal.ofReal ((1 / 2) ^ n) = 2 := by
    simp_rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [ENNReal.tsum_geometric]
    rw [show ENNReal.ofReal (1 / 2) = 2⁻¹ by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp, ENNReal.one_sub_inv_two, inv_inv]
  rw [h2] at this
  exact absurd this (by simp)

/-- S000054 has P000087. -/
@[pibase_trait]
theorem hasGroupTopology : HasGroupTopology DoublePointedReals := by
  let e : DP ≃ Multiplicative (ℝ × ZMod 2) :=
    (Equiv.prodCongr (Equiv.refl ℝ) (WithTopology.equiv (Fin 2) ⊤)).trans Multiplicative.ofAdd
  let _ : Group DP := e.group
  refine ⟨⟨inferInstance, { continuous_mul := ?_, continuous_inv := ?_ }⟩⟩
  · refine Continuous.prodMk ?_ continuous_of_indiscreteTopology
    exact (show Continuous fun p : DP × DP ↦ p.1.1 + p.2.1 by fun_prop)
  · refine Continuous.prodMk ?_ continuous_of_indiscreteTopology
    exact (show Continuous fun p : DP ↦ -p.1 by fun_prop)

end PiBase.DoublePointedReals
