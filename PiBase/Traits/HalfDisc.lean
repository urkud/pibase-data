module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.HasClosedDiscreteSubsetOfSizeContinuum
public import PiBase.Properties.HasCoarserSeparableMetrizableTopology
public import PiBase.Properties.LocallyMetrizableSpace
public import PiBase.Properties.LocallyInjectivelyPathConnectedSpace
public import PiBase.Properties.InjectivelyPathConnectedSpace
public import PiBase.Properties.CountablyMetacompactSpace
public import PiBase.Properties.PseudocompactSpace
public import PiBase.Properties.SemiregularSpace
public import PiBase.Spaces.HalfDisc
public import PiBase.Lemmas.HalfDisc

/-!
# Traits of `HalfDisc` (S000070)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.HalfDisc

/-- S000070 has P000010 false. -/
@[pibase_trait]
theorem not_semiregularSpace : ¬SemiregularSpace HalfDisc := by
  rintro ⟨B, hB, hreg⟩
  set p : HalfDisc.Carrier := ⟨(0, 0), le_rfl⟩ with hp
  have hW : IsOpen (WithTopology.ofTopology ⁻¹' Nb p.val univ : Set HalfDisc) :=
    isOpen_Nb isOpen_univ (fun _ ↦ mem_univ _)
  have hpW : toH p ∈ (WithTopology.ofTopology ⁻¹' Nb p.val univ : Set HalfDisc) :=
    mem_Nb_self (mem_univ _)
  obtain ⟨O, hOB, hxO, hOW⟩ := hB.exists_subset_of_mem_open hpW hW
  obtain ⟨r, hr, hrO⟩ := mem_nhds_toH_iff.1 ((hB.isOpen hOB).mem_nhds hxO)
  set z : HalfDisc.Carrier := ⟨(r / 2, 0), le_rfl⟩ with hz
  have hball : Metric.ball z.val (r / 2) ⊆ Metric.ball p.val r := by
    intro y hy
    have : dist y p.val ≤ dist y z.val + dist z.val p.val := dist_triangle _ _ _
    have h2 : dist z.val p.val = r / 2 := by
      simp [hz, hp, Prod.dist_eq, abs_of_pos hr]
      positivity
    rw [Metric.mem_ball] at hy ⊢
    linarith
  have hH : ∀ q' : HalfDisc.Carrier, 0 < q'.val.2 → q'.val ∈ Metric.ball z.val (r / 2) →
      toH q' ∈ O := fun q' h1 h2 ↦ hrO q' (Or.inr ⟨h1, hball h2⟩)
  have hzc : toH z ∈ closure O := by
    rw [mem_closure_iff_nhds_basis (hasBasis_nhds_toH z)]
    intro ρ hρ
    obtain ⟨q', hq', h1, -⟩ := exists_mem_Nb_rat z (lt_min hρ (half_pos hr))
    have h2 := mem_Nb_ball (lt_min hρ (half_pos hr)) hq'
    exact ⟨toH q', hH q' h1 (Metric.ball_subset_ball (min_le_right _ _) h2),
      q', Nb_mono (Metric.ball_subset_ball (min_le_left _ _)) hq', rfl⟩
  have hzi : toH z ∈ interior (closure O) := by
    refine interior_maximal (t := WithTopology.ofTopology ⁻¹' Nb z.val (Metric.ball z.val (r / 2)))
      ?_ ?_ (mem_Nb_self (Metric.mem_ball_self (half_pos hr)))
    · rintro x hx
      obtain ⟨q', rfl⟩ := WithTopology.toTopology_surjective tH x
      rcases hx with ⟨h1, -⟩ | ⟨h1, h2⟩
      · rw [show q' = z from Subtype.ext h1]
        exact hzc
      · exact subset_closure (hH q' h1 h2)
    · exact isOpen_Nb Metric.isOpen_ball (fun _ ↦ Metric.mem_ball_self (half_pos hr))
  rw [hreg O hOB] at hzi
  have := hOW hzi
  rcases this with ⟨h1, -⟩ | ⟨h1, -⟩
  · have := congrArg Prod.fst h1
    simp [hz, hp] at this
    linarith
  · simp [hz] at h1

/-- S000070 has P000022 false. -/
@[pibase_trait]
theorem not_pseudocompactSpace : ¬PseudocompactSpace HalfDisc := by
  rintro ⟨h⟩
  obtain ⟨C, hC⟩ := h ⟨fun x ↦ (pt x).2, continuous_snd.comp continuous_pt⟩
  have := hC (toH ⟨(0, |C| + 1), by simp; positivity⟩)
  simp only [ContinuousMap.coe_mk] at this
  rw [abs_of_nonneg (by positivity)] at this
  linarith [le_abs_self C, abs_nonneg C]

/-- S000070 has P000026. -/
@[pibase_trait]
theorem separableSpace : TopologicalSpace.SeparableSpace HalfDisc := by
  have hD : ((pt ⁻¹' range (fun p : ℚ × ℚ ↦ ((p.1 : ℝ), (p.2 : ℝ)))) ∩ {x | 0 < (pt x).2} :
      Set HalfDisc).Countable :=
    ((countable_range _).preimage pt_injective).mono inter_subset_left
  refine ⟨⟨_, hD, ?_⟩⟩
  intro x
  obtain ⟨q, rfl⟩ := WithTopology.toTopology_surjective tH x
  rw [mem_closure_iff_nhds_basis (hasBasis_nhds_toH q)]
  intro r hr
  obtain ⟨q', hq', h1, h2⟩ := exists_mem_Nb_rat q hr
  exact ⟨toH q', ⟨h2, h1⟩, q', hq', rfl⟩

/-- S000070 has P000033. -/
@[pibase_trait]
theorem countablyMetacompactSpace : CountablyMetacompactSpace HalfDisc := by
  refine ⟨fun 𝒰 h𝒰 hc ↦ ?_⟩
  obtain ⟨hopen, hcov⟩ := h𝒰
  have hne : 𝒰.Nonempty := by
    obtain ⟨U, hU, -⟩ := (mem_sUnion.1 (hcov.symm ▸ mem_univ (toH ⟨(0, 0), le_rfl⟩)))
    exact ⟨U, hU⟩
  obtain ⟨u, rfl⟩ := hc.exists_eq_range hne
  obtain ⟨𝒱, ho, hc', hr, hf⟩ := exists_pointFinite_refinement u
    (fun n ↦ hopen _ ⟨n, rfl⟩) (fun x ↦ by
      obtain ⟨U, ⟨n, rfl⟩, hx⟩ := mem_sUnion.1 (hcov.symm ▸ mem_univ x)
      exact ⟨n, hx⟩)
  refine ⟨𝒱, ⟨ho, eq_univ_of_forall fun x ↦ ?_⟩, fun V hV ↦ ?_, hf⟩
  · obtain ⟨V, hV, hx⟩ := hc' x
    exact mem_sUnion.2 ⟨V, hV, hx⟩
  · obtain ⟨n, hn⟩ := hr V hV
    exact ⟨u n, ⟨n, rfl⟩, hn⟩

/-- S000070 has P000038. -/
@[pibase_trait]
theorem injectivelyPathConnectedSpace : InjectivelyPathConnectedSpace HalfDisc := by
  exact ⟨exists_injective_path⟩

/-- S000070 has P000043. -/
@[pibase_trait]
theorem locallyInjectivelyPathConnectedSpace : LocallyInjectivelyPathConnectedSpace HalfDisc := by
  refine ⟨isTopologicalBasis_of_isOpen_of_nhds (fun U hU ↦ hU.1) ?_⟩
  intro x U hxU hU
  obtain ⟨q, rfl⟩ := WithTopology.toTopology_surjective tH x
  obtain ⟨r, hr, hrU⟩ := mem_nhds_toH_iff.1 (hU.mem_nhds hxU)
  refine ⟨NbSet q r, ⟨isOpen_NbSet q hr, injectivelyPathConnected_NbSet q hr⟩,
    mem_NbSet_self q hr, fun y hy ↦ ?_⟩
  simpa using hrU _ hy

/-- S000070 has P000082. -/
@[pibase_trait]
theorem locallyMetrizableSpace : LocallyMetrizableSpace HalfDisc := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨q, rfl⟩ := WithTopology.toTopology_surjective tH x
  refine ⟨NbSet q 1, (isOpen_NbSet q one_pos).mem_nhds (mem_NbSet_self q one_pos), ?_⟩
  have hind := isInducing_pt_of_subsingleton _ (NbSet_subsingleton q 1)
  exact (Topology.IsEmbedding.mk hind (fun a b h ↦ Subtype.ext (pt_injective h))).metrizableSpace

/-- S000070 has P000166. -/
@[pibase_trait]
theorem hasCoarserSeparableMetrizableTopology :
    HasCoarserSeparableMetrizableTopology HalfDisc := by
  refine ⟨⟨eucTop, ?_, ?_, ?_⟩⟩
  · show _ ≤ induced pt _
    exact continuous_iff_le_induced.1 continuous_pt
  · exact @Topology.IsEmbedding.separableSpace _ _ eucTop _ _ _ isEmbedding_pt
  · exact @Topology.IsEmbedding.metrizableSpace _ _ eucTop _ _ _ isEmbedding_pt

/-- S000070 has P000227. -/
@[pibase_trait]
theorem hasClosedDiscreteSubsetOfSizeContinuum :
    HasClosedDiscreteSubsetOfSizeContinuum HalfDisc := by
  refine ⟨{x | (pt x).2 = 0},
    isClosed_eq (continuous_snd.comp continuous_pt) continuous_const, ?_, ?_⟩
  · rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨x, hx⟩
    obtain ⟨q, rfl⟩ := WithTopology.toTopology_surjective tH x
    rw [isOpen_induced_iff]
    refine ⟨WithTopology.ofTopology ⁻¹' Nb q.val univ, ?_, ?_⟩
    · exact isOpen_Nb isOpen_univ (fun _ ↦ mem_univ _)
    · ext ⟨y, hy⟩
      obtain ⟨q', rfl⟩ := WithTopology.toTopology_surjective tH y
      simp only [mem_preimage, mem_singleton_iff, Subtype.mk.injEq]
      constructor
      · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
        · exact congrArg toH (Subtype.ext h1)
        · exact absurd hy (by simp [pt] at *; linarith)
      · intro h
        rw [WithTopology.toTopology_inj] at h
        subst h
        exact Or.inl ⟨rfl, hx⟩
  · have : Cardinal.mk {x : HalfDisc | (pt x).2 = 0} = Cardinal.mk ℝ := by
      refine Cardinal.mk_congr (Equiv.ofBijective (fun x ↦ (pt x.1).1) ⟨?_, ?_⟩)
      · intro x y hxy
        refine Subtype.ext (pt_injective (Prod.ext hxy ?_))
        rw [x.2, y.2]
      · intro a
        exact ⟨⟨toH ⟨(a, 0), le_rfl⟩, rfl⟩, rfl⟩
    rw [this, Cardinal.mk_real]

end PiBase.HalfDisc
