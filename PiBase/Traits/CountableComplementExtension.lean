module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.CountableSetsDiscrete
public import PiBase.Properties.HasCoarserSeparableMetrizableTopology
public import PiBase.Properties.RothbergerSpace
public import PiBase.Properties.CardinalityEqContinuum
public import PiBase.Properties.SemiregularSpace
public import PiBase.Spaces.CountableComplementExtension
public import PiBase.Lemmas.RealCountable
public import PiBase.Lemmas.Rothberger

/-!
# Traits of `CountableComplementExtension` (S000055)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.CountableComplementExtension

/-- The topology defining `CountableComplementExtension`. -/
private abbrev tt : TopologicalSpace ℝ := generateFrom
  {S | ∃ V : Set ℝ, (IsOpen V ∨ Vᶜ.Countable) ∧ S = {x : ℝ | x ∈ V}}

private abbrev ofT : CountableComplementExtension → ℝ := WithTopology.ofTopology
private abbrev toT : ℝ → CountableComplementExtension := WithTopology.toTopology tt

private lemma isOpen_tt_iff {W : Set ℝ} : IsOpen[tt] W ↔
    ∀ x ∈ W, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ ∃ N : Set ℝ, N.Countable ∧ U \ N ⊆ W := by
  constructor
  · intro h
    induction h with
    | basic S hS =>
      obtain ⟨V, hV | hV, rfl⟩ := hS
      · exact fun x hx ↦ ⟨V, hV, hx, ∅, countable_empty, by simp⟩
      · exact fun x hx ↦ ⟨univ, isOpen_univ, trivial, Vᶜ, hV, by simp [sdiff_eq]⟩
    | univ => exact fun x _ ↦ ⟨univ, isOpen_univ, trivial, ∅, countable_empty, by simp⟩
    | inter S T _ _ hS hT =>
      rintro x ⟨hxS, hxT⟩
      obtain ⟨U, hU, hxU, N, hN, hUN⟩ := hS x hxS
      obtain ⟨U', hU', hxU', N', hN', hUN'⟩ := hT x hxT
      refine ⟨U ∩ U', hU.inter hU', ⟨hxU, hxU'⟩, N ∪ N', hN.union hN', ?_⟩
      rintro y ⟨⟨hy, hy'⟩, hyN⟩
      rw [mem_union, not_or] at hyN
      exact ⟨hUN ⟨hy, hyN.1⟩, hUN' ⟨hy', hyN.2⟩⟩
    | sUnion S _ h =>
      rintro x ⟨T, hT, hxT⟩
      obtain ⟨U, hU, hxU, N, hN, hUN⟩ := h T hT x hxT
      exact ⟨U, hU, hxU, N, hN, hUN.trans (subset_sUnion_of_mem hT)⟩
  · intro h
    choose! U hU hxU N hN hUN using h
    have : W = ⋃ x ∈ W, (U x ∩ (N x \ {x})ᶜ) := by
      refine Subset.antisymm (fun x hx ↦ mem_biUnion hx ⟨hxU x hx, fun h ↦ h.2 rfl⟩) ?_
      refine iUnion₂_subset fun x hx y hy ↦ ?_
      by_cases hyx : y = x
      · exact hyx ▸ hx
      · exact hUN x hx ⟨hy.1, fun h ↦ hy.2 ⟨h, hyx⟩⟩
    rw [this]
    refine @isOpen_biUnion ℝ _ tt _ _ fun x hx ↦ ?_
    refine @IsOpen.inter ℝ tt _ _ (isOpen_generateFrom_of_mem ⟨U x, Or.inl (hU x hx), rfl⟩)
      (isOpen_generateFrom_of_mem ⟨(N x \ {x})ᶜ, Or.inr ?_, rfl⟩)
    rw [compl_compl]
    exact (hN x hx).mono sdiff_subset

private lemma isOpen_iff {s : Set CountableComplementExtension} :
    IsOpen s ↔ ∀ x ∈ s, ∃ U : Set ℝ, IsOpen U ∧ ofT x ∈ U ∧ ∃ N : Set ℝ, N.Countable ∧
      ∀ y ∈ U, y ∉ N → toT y ∈ s := by
  rw [WithTopology.isOpen_iff, isOpen_tt_iff]
  constructor
  · intro h x hx
    obtain ⟨U, hU, hxU, N, hN, hsub⟩ := h (ofT x) hx
    exact ⟨U, hU, hxU, N, hN, fun y hy hyN ↦ hsub ⟨hy, hyN⟩⟩
  · intro h y hy
    obtain ⟨U, hU, hxU, N, hN, hsub⟩ := h (toT y) hy
    exact ⟨U, hU, hxU, N, hN, fun z hz ↦ hsub z hz.1 hz.2⟩

private lemma continuous_ofT : Continuous ofT :=
  continuous_def.2 fun U hU ↦ isOpen_iff.2 fun _ hx ↦
    ⟨U, hU, hx, ∅, countable_empty, fun _ hy _ ↦ hy⟩

private lemma mem_closure_of_subset {U N : Set ℝ} {B : Set CountableComplementExtension}
    (hU : IsOpen U) (hN : N.Countable) (hB : ∀ y ∈ U, y ∉ N → toT y ∈ B)
    {x : CountableComplementExtension} (hx : ofT x ∈ U) : x ∈ closure B := by
  rw [mem_closure_iff]
  intro o ho hxo
  obtain ⟨U', hU', hxU', N', hN', hsub⟩ := isOpen_iff.1 ho x hxo
  obtain ⟨y, ⟨hy, hy'⟩, hyN⟩ := exists_mem_isOpen_diff_of_countable (hU.inter hU')
    ⟨_, hx, hxU'⟩ (hN.union hN')
  rw [mem_union, not_or] at hyN
  exact ⟨toT y, hsub y hy' hyN.2, hB y hy hyN.1⟩

private lemma isOpen_preimage_toT_of_isClopen {s : Set CountableComplementExtension}
    (hs : IsClopen s) : IsOpen (toT ⁻¹' s) := by
  refine isOpen_iff_forall_mem_open.2 fun z hz ↦ ?_
  obtain ⟨U, hU, hzU, N, hN, hsub⟩ := isOpen_iff.1 hs.isOpen (toT z) hz
  refine ⟨U, fun w hw ↦ ?_, hU, hzU⟩
  have : toT w ∈ closure s := mem_closure_of_subset hU hN hsub hw
  rwa [hs.isClosed.closure_eq] at this

/-- S000055 has P000010 false. -/
@[pibase_trait]
theorem not_semiregularSpace : ¬SemiregularSpace CountableComplementExtension := by
  rintro ⟨B, hB, hreg⟩
  set O : Set CountableComplementExtension :=
    {x | ofT x = 0 ∨ ofT x ∉ range ((↑) : ℚ → ℝ)} with hO
  have hOo : IsOpen O := by
    refine isOpen_iff.2 fun x _ ↦ ⟨univ, isOpen_univ, trivial, range ((↑) : ℚ → ℝ),
      countable_range _, fun y _ hy ↦ Or.inr hy⟩
  obtain ⟨b, hb, h0b, hbO⟩ := hB.exists_subset_of_mem_open (a := toT 0)
    (by exact Or.inl rfl) hOo
  obtain ⟨U, hU, hxU, N, hN, hsub⟩ := isOpen_iff.1 (hB.isOpen hb) _ h0b
  have h1 : ofT ⁻¹' U ⊆ b := by
    rw [← hreg b hb]
    exact interior_maximal (fun x hx ↦ mem_closure_of_subset hU hN hsub hx)
      (hU.preimage continuous_ofT)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 hxU
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
  have hqU : (q : ℝ) ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by exact_mod_cast hq0)]
    exact hqε)
  have := hbO (h1 (show ofT (toT (q : ℝ)) ∈ U from hqU))
  rcases this with h | h
  · exact absurd h (by simp; exact_mod_cast hq0.ne')
  · exact h ⟨q, rfl⟩

/-- S000055 has P000018. -/
@[pibase_trait]
theorem lindelofSpace : LindelofSpace CountableComplementExtension := by
  refine ⟨isLindelof_of_countable_subcover fun {ι} W hWo hsW ↦ ?_⟩
  choose i hi using fun x ↦ mem_iUnion.1 (hsW (mem_univ x))
  choose V hV hxV N hN hVN using fun x ↦ isOpen_iff.1 (hWo (i x)) x (hi x)
  obtain ⟨r, hr, hrV⟩ := (isLindelof_univ (X := ℝ)).elim_countable_subcover V hV
    (fun y _ ↦ mem_iUnion.2 ⟨toT y, hxV (toT y)⟩)
  have hM : (toT '' ⋃ x ∈ r, N x).Countable := (hr.biUnion fun x _ ↦ hN x).image _
  refine ⟨i '' r ∪ i '' (toT '' ⋃ x ∈ r, N x), (hr.image _).union (hM.image _), fun p _ ↦ ?_⟩
  by_cases hp : ofT p ∈ ⋃ x ∈ r, N x
  · exact mem_biUnion (Or.inr ⟨_, ⟨ofT p, hp, rfl⟩, rfl⟩) (hi p)
  · obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 (hrV (mem_univ (ofT p)))
    have := hVN x _ hpx (fun h ↦ hp (mem_biUnion hx h))
    exact mem_biUnion (Or.inl ⟨x, hx, rfl⟩) this

/-- S000055 has P000028 false. -/
@[pibase_trait]
theorem not_firstCountableTopology : ¬FirstCountableTopology CountableComplementExtension := by
  intro h
  obtain ⟨u, hu⟩ := (𝓝 (toT 0)).exists_antitone_basis
  have : ∀ n, ∃ y : ℝ, y ≠ 0 ∧ toT y ∈ u n := fun n ↦ by
    obtain ⟨W, hWu, hWo, hxW⟩ := mem_nhds_iff.1 (hu.mem n)
    obtain ⟨U, hU, hxU, N, hN, hsub⟩ := isOpen_iff.1 hWo _ hxW
    obtain ⟨y, hyU, hyN⟩ := exists_mem_isOpen_diff_of_countable hU ⟨_, hxU⟩
      (hN.union (countable_singleton 0))
    rw [mem_union, not_or] at hyN
    exact ⟨y, hyN.2, hWu (hsub y hyU hyN.1)⟩
  choose y hy0 hyu using this
  set O : Set CountableComplementExtension := {x | ∀ n, ofT x ≠ y n} with hO
  have hOo : IsOpen O := isOpen_iff.2 fun x _ ↦ ⟨univ, isOpen_univ, trivial, range y,
    countable_range _, fun z _ hz n ↦ fun h ↦ hz ⟨n, h.symm⟩⟩
  have hOn : O ∈ 𝓝 (toT 0) := hOo.mem_nhds fun n h ↦ hy0 n h.symm
  obtain ⟨n, -, hn⟩ := hu.1.mem_iff.1 hOn
  exact hn (hyu n) n rfl

/-- S000055 has P000036. -/
@[pibase_trait]
theorem preconnectedSpace : PreconnectedSpace CountableComplementExtension := by
  refine preconnectedSpace_iff_clopen.2 fun s hs ↦ ?_
  have h1 := isOpen_preimage_toT_of_isClopen hs
  have h2 := isOpen_preimage_toT_of_isClopen hs.compl
  rcases isClopen_iff.1 (⟨isOpen_compl_iff.1 h2, h1⟩ : IsClopen (toT ⁻¹' s)) with h | h
  · left
    exact eq_empty_of_forall_notMem fun x hx ↦ (eq_empty_iff_forall_notMem.1 h (ofT x)) hx
  · right
    exact eq_univ_of_forall fun x ↦ show ofT x ∈ toT ⁻¹' s from h ▸ mem_univ (ofT x)

/-- S000055 has P000065. -/
@[pibase_trait]
theorem cardinalityEqContinuum : CardinalityEqContinuum CountableComplementExtension :=
  ⟨by rw [Cardinal.mk_congr (WithTopology.equiv ℝ _), Cardinal.mk_real]⟩

/-- S000055 has P000068 false. -/
@[pibase_trait]
theorem not_rothbergerSpace : ¬RothbergerSpace CountableComplementExtension :=
  not_rothbergerSpace_of_surjective ⟨ofT, continuous_ofT⟩ fun y ↦ ⟨toT y, rfl⟩

/-- S000055 has P000166. -/
@[pibase_trait]
theorem hasCoarserSeparableMetrizableTopology :
    HasCoarserSeparableMetrizableTopology CountableComplementExtension := by
  refine ⟨⟨TopologicalSpace.induced ofT inferInstance, continuous_iff_le_induced.1 continuous_ofT,
    ?_, ?_⟩⟩
  · let := TopologicalSpace.induced ofT (inferInstance : TopologicalSpace ℝ)
    have hind : Topology.IsInducing ofT := ⟨rfl⟩
    have := hind.secondCountableTopology
    infer_instance
  · let := TopologicalSpace.induced ofT (inferInstance : TopologicalSpace ℝ)
    have hemb : Topology.IsEmbedding ofT := ⟨⟨rfl⟩, WithTopology.ofTopology_injective _⟩
    exact hemb.metrizableSpace

/-- S000055 has P000168. -/
@[pibase_trait]
theorem countableSetsDiscrete : CountableSetsDiscrete CountableComplementExtension := by
  refine ⟨fun S hS ↦ discreteTopology_iff_isOpen_singleton.2 fun ⟨x, hx⟩ ↦ ?_⟩
  rw [isOpen_induced_iff]
  refine ⟨(S \ {x})ᶜ, isOpen_iff.2 fun z _ ↦ ⟨univ, isOpen_univ, trivial, ofT '' (S \ {x}),
    (hS.mono sdiff_subset).image _, fun y _ hy hmem ↦ hy ⟨_, hmem, rfl⟩⟩, ?_⟩
  ext ⟨y, hy⟩
  simp only [mem_preimage, mem_compl_iff, Set.mem_sdiff, mem_singleton_iff, Subtype.mk.injEq]
  exact ⟨fun h ↦ by_contra fun hne ↦ h ⟨hy, hne⟩, fun h ⟨_, hne⟩ ↦ hne h⟩

end PiBase.CountableComplementExtension
