module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.StronglyChoquetSpace
public import PiBase.Properties.HasCutPoint
public import PiBase.Properties.HasCountableNetwork
public import PiBase.Properties.HereditarilySeparableSpace
public import PiBase.Properties.HasCoarserSeparableMetrizableTopology
public import PiBase.Properties.OmegaLindelofSpace
public import PiBase.Properties.GDeltaSpace
public import PiBase.Properties.SemimetrizableSpace
public import PiBase.Properties.FixedPointProperty
public import PiBase.Properties.HomogeneousSpace
public import PiBase.Properties.LocallyMetrizableSpace
public import PiBase.Properties.MengerSpace
public import PiBase.Properties.LocallyInjectivelyPathConnectedSpace
public import PiBase.Properties.InjectivelyPathConnectedSpace
public import PiBase.Properties.PseudocompactSpace
public import PiBase.Properties.SemiregularSpace
public import PiBase.Spaces.DeletedRadius
public import PiBase.Lemmas.DeletedRadius
public import PiBase.Lemmas.DeletedRadiusChoquet
public import PiBase.Lemmas.DeletedRadiusPath
public import PiBase.Lemmas.DeletedRadiusOmega

/-!
# Traits of `DeletedRadius` (S000069)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.DeletedRadius

/-- S000069 has P000010 false. -/
@[pibase_trait]
theorem not_semiregularSpace : ¬SemiregularSpace DeletedRadius := by
  rintro ⟨B, hB, hreg⟩
  have hU : IsOpen (ofT ⁻¹' disc ((0 : ℝ), (0 : ℝ)) 1 : Set DeletedRadius) :=
    isOpen_ofT_preimage_iff.2 (isOpen_disc one_pos)
  obtain ⟨O, hOB, hxO, hOU⟩ := hB.exists_subset_of_mem_open
    (a := toT ((0 : ℝ), (0 : ℝ))) (mem_disc_self one_pos) hU
  obtain ⟨ε, hε, hεO⟩ := mem_nhds_toT_iff.1 ((hB.isOpen hOB).mem_nhds hxO)
  have hy : toT ((ε / 2 : ℝ), (0 : ℝ)) ∈ interior (closure O) := by
    refine interior_maximal (t := ofT ⁻¹' ball ((0 : ℝ), (0 : ℝ)) ε) ?_
      ((isOpen_ball _ _).preimage continuous_ofT) ?_
    · intro x hx
      refine closure_mono ?_ (toT_mem_closure_disc hx)
      exact fun z hz ↦ hεO _ hz
    · show (ε / 2 - 0) ^ 2 + (0 - 0) ^ 2 < ε ^ 2
      nlinarith
  rw [hreg O hOB] at hy
  have := hOU hy
  exact this.2 ⟨rfl, by simp; positivity⟩

/-- S000069 has P000018. -/
@[pibase_trait]
theorem lindelofSpace : LindelofSpace DeletedRadius := by
  exact ⟨isLindelof_of_countable_subcover fun U hU hcov ↦ exists_countable_subcover U hU hcov⟩

/-- S000069 has P000022 false. -/
@[pibase_trait]
theorem not_pseudocompactSpace : ¬PseudocompactSpace DeletedRadius := by
  rintro ⟨h⟩
  obtain ⟨C, hC⟩ := h ⟨fun x ↦ (ofT x).2, continuous_snd.comp continuous_ofT⟩
  have := hC (toT (0, |C| + 1))
  simp only [ContinuousMap.coe_mk] at this
  rw [abs_of_nonneg (by positivity)] at this
  linarith [le_abs_self C, abs_nonneg C]

/-- S000069 has P000028. -/
@[pibase_trait]
theorem firstCountableTopology : FirstCountableTopology DeletedRadius := by
  exact ⟨fun x ↦ (hasBasis_nhds_nat x).isCountablyGenerated⟩

/-- S000069 has P000038. -/
@[pibase_trait]
theorem injectivelyPathConnectedSpace : InjectivelyPathConnectedSpace DeletedRadius := by
  exact ⟨exists_injective_path⟩

/-- S000069 has P000043. -/
@[pibase_trait]
theorem locallyInjectivelyPathConnectedSpace :
    LocallyInjectivelyPathConnectedSpace DeletedRadius := by
  refine ⟨isTopologicalBasis_of_isOpen_of_nhds (fun U hU ↦ hU.1) ?_⟩
  intro x U hxU hU
  obtain ⟨ε, hε, hεU⟩ := mem_nhds_iff.1 (hU.mem_nhds hxU)
  exact ⟨DSet (ofT x) ε, ⟨isOpen_DSet _ hε, injectivelyPathConnected_DSet _ hε⟩,
    mem_disc_self hε, fun y hy ↦ by simpa using hεU _ hy⟩

/-- S000069 has P000082 false. -/
@[pibase_trait]
theorem not_locallyMetrizableSpace : ¬LocallyMetrizableSpace DeletedRadius := by
  rintro ⟨h⟩
  obtain ⟨U, hU, hmet⟩ := h (toT ((0 : ℝ), (0 : ℝ)))
  obtain ⟨ε, hε, hεU⟩ := mem_nhds_toT_iff.1 hU
  have hreg : RegularSpace U := inferInstance
  refine not_regularSpace_of_ball_subset U (-ε / 2, 0) (ρ := ε / 2) (by positivity) ?_ hreg
  intro x hx
  have hx' : (ofT x).1 - -ε / 2 |> fun a ↦ a ^ 2 + ((ofT x).2 - 0) ^ 2 < (ε / 2) ^ 2 := hx
  have h1 : (ofT x).1 < 0 := by nlinarith [sq_nonneg (ofT x).2]
  refine hεU _ ⟨?_, fun h ↦ absurd h.2 (not_lt.2 h1.le)⟩
  show ((ofT x).1 - 0) ^ 2 + ((ofT x).2 - 0) ^ 2 < ε ^ 2
  nlinarith [sq_nonneg (ofT x).2]

/-- S000069 has P000086. -/
@[pibase_trait]
theorem homogeneousSpace : HomogeneousSpace DeletedRadius := by
  exact ⟨fun a b ↦ ⟨translate (ofT b - ofT a), by simp [translate]⟩⟩

/-- S000069 has P000089 false. -/
@[pibase_trait]
theorem not_fixedPointProperty : ¬FixedPointProperty DeletedRadius := by
  rintro ⟨h⟩
  obtain ⟨x, hx⟩ := h (translate (1, 0)).toContinuousMap
  have := congrArg (fun y : DeletedRadius ↦ (ofT y).1) hx
  simp [translate] at this

/-- S000069 has P000102 false. -/
@[pibase_trait]
theorem not_semimetrizableSpace : ¬SemimetrizableSpace DeletedRadius := by
  rintro ⟨d, hd0, hd, hsymm, hbasis⟩
  have h : ∀ r : ℝ, ∃ n : ℕ, {y | d (toT (r, 0)) y < 1 / ((n : ℝ) + 1)} ⊆
      ofT ⁻¹' disc (r, 0) 1 := by
    intro r
    have hU : ofT ⁻¹' disc (r, 0) 1 ∈ 𝓝 (toT (r, (0 : ℝ))) :=
      (isOpen_ofT_preimage_iff.2 (isOpen_disc one_pos)).mem_nhds (mem_disc_self one_pos)
    obtain ⟨ε, hε, hsub⟩ := (hbasis (toT (r, 0))).mem_iff.1 hU
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact ⟨n, fun y hy ↦ hsub (lt_trans hy hn)⟩
  let A : ℕ → Set ℝ := fun n ↦
    {r | {y | d (toT (r, 0)) y < 1 / ((n : ℝ) + 1)} ⊆ ofT ⁻¹' disc (r, 0) 1}
  have hcover : (univ : Set ℝ) ⊆ ⋃ n, A n := fun r _ ↦ by
    obtain ⟨n, hn⟩ := h r
    exact mem_iUnion.2 ⟨n, hn⟩
  have hnc : ∃ n, ¬ (A n).Countable := by
    by_contra hc
    push Not at hc
    exact Cardinal.not_countable_real ((countable_iUnion hc).mono hcover)
  obtain ⟨n, hn⟩ := hnc
  obtain ⟨x, hxA, hxl⟩ := exists_left_limit hn
  have hU' : {y | d (toT (x, 0)) y < 1 / ((n : ℝ) + 1)} ∈ 𝓝 (toT (x, (0 : ℝ))) :=
    (hbasis _).mem_of_mem (by positivity)
  obtain ⟨δ, hδ, hδU⟩ := mem_nhds_toT_iff.1 hU'
  obtain ⟨y, hyA, hy1, hy2⟩ := hxl δ hδ
  have h1 : d (toT (x, 0)) (toT (y, 0)) < 1 / ((n : ℝ) + 1) :=
    hδU (y, 0) ⟨by show (y - x) ^ 2 + (0 - 0) ^ 2 < δ ^ 2; nlinarith, fun h ↦ by linarith [h.2]⟩
  have h2 : toT (x, (0 : ℝ)) ∈ {z | d (toT (y, 0)) z < 1 / ((n : ℝ) + 1)} := by
    simpa [hsymm] using h1
  exact (hyA h2).2 ⟨rfl, hy2⟩

/-- S000069 has P000132. -/
@[pibase_trait]
theorem gDeltaSpace : GDeltaSpace DeletedRadius := by
  exact ⟨fun F hF ↦ isGδ_of_isClosed hF⟩

/-- S000069 has P000149 false. -/
@[pibase_trait]
theorem not_omegaLindelofSpace : ¬OmegaLindelofSpace DeletedRadius := by
  rintro ⟨h⟩
  set 𝒰 : Set (Set DeletedRadius) := {U | IsOpen U ∧ (antiDiag U).Finite} with h𝒰
  have hω : IsOmegaCover 𝒰 := by
    refine ⟨fun U hU ↦ hU.1, ?_, fun F hF ↦ ?_⟩
    · intro hU
      have := hU.2
      have h2 : antiDiag (univ : Set DeletedRadius) = univ := by
        ext x; simp [antiDiag]
      rw [h2] at this
      exact infinite_univ this
    · obtain ⟨U, hU1, hU2, hFU⟩ := exists_open_finite_antiDiag hF
      exact ⟨U, ⟨hU1, hU2⟩, hFU⟩
  obtain ⟨𝒱, h𝒱, hc, hω'⟩ := h 𝒰 hω
  obtain ⟨F, hF, hnF⟩ := exists_finite_not_subset 𝒱 (fun V hV ↦ (h𝒱 hV).2) hc
  obtain ⟨V, hV, hFV⟩ := hω'.2.2 F hF
  exact hnF V hV hFV

/-- S000069 has P000166. -/
@[pibase_trait]
theorem hasCoarserSeparableMetrizableTopology :
    HasCoarserSeparableMetrizableTopology DeletedRadius := by
  refine ⟨⟨eucTop, ?_, ?_, ?_⟩⟩
  · show _ ≤ induced ofT _
    exact continuous_iff_le_induced.1 continuous_ofT
  · exact @Topology.IsEmbedding.separableSpace _ _ eucTop _ _ _ isEmbedding_ofT
  · exact @Topology.IsEmbedding.metrizableSpace _ _ eucTop _ _ _ isEmbedding_ofT

/-- S000069 has P000180. -/
@[pibase_trait]
theorem hereditarilySeparableSpace : HereditarilySeparableSpace DeletedRadius := by
  refine ⟨fun S ↦ ?_⟩
  obtain ⟨c, hcS, hcc, hSc⟩ := exists_countable_subset_closure S
  refine ⟨⟨Subtype.val ⁻¹' c, hcc.preimage Subtype.val_injective, ?_⟩⟩
  rw [dense_iff_closure_eq, Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
    image_preimage_eq_of_subset (by simpa using hcS)]
  exact eq_univ_of_forall fun x ↦ hSc x.2

/-- S000069 has P000182 false. -/
@[pibase_trait]
theorem not_hasCountableNetwork : ¬HasCountableNetwork DeletedRadius := by
  rintro ⟨𝒩, hnet, hc⟩
  have h : ∀ r : ℝ, ∃ A ∈ 𝒩, toT (r, 0) ∈ A ∧ A ⊆ ofT ⁻¹' disc (r, 0) 1 := fun r ↦
    hnet _ (isOpen_ofT_preimage_iff.2 (isOpen_disc one_pos)) _ (mem_disc_self one_pos)
  choose f hf1 hf2 hf3 using h
  have hinj : Function.Injective (fun r ↦ (⟨f r, hf1 r⟩ : 𝒩)) := by
    intro r s hrs
    have hrs' : f r = f s := congrArg Subtype.val hrs
    have h1 : toT (s, 0) ∈ ofT ⁻¹' disc (r, 0) 1 := hf3 r (hrs' ▸ hf2 s)
    have h2 : toT (r, 0) ∈ ofT ⁻¹' disc (s, 0) 1 := hf3 s (hrs' ▸ hf2 r)
    have h1' : ¬ (r < s) := fun h ↦ h1.2 ⟨rfl, h⟩
    have h2' : ¬ (s < r) := fun h ↦ h2.2 ⟨rfl, h⟩
    exact le_antisymm (not_lt.1 h2') (not_lt.1 h1')
  have : Countable 𝒩 := hc.to_subtype
  have : Countable ℝ := hinj.countable
  exact Cardinal.not_countable_real (Set.countable_univ_iff.2 this)

/-- S000069 has P000204 false. -/
@[pibase_trait]
theorem not_hasCutPoint : ¬HasCutPoint DeletedRadius := by
  rintro ⟨⟨p, hp⟩⟩
  exact hp (isPreconnected_compl_singleton p)

/-- S000069 has P000206. -/
@[pibase_trait]
theorem stronglyChoquetSpace : StronglyChoquetSpace DeletedRadius := by
  exact ⟨⟨strat, fun n h ho hx ↦ strat_spec n h ho hx, fun m hm hn ↦ nonempty_iInter m hm hn⟩⟩

end PiBase.DeletedRadius
