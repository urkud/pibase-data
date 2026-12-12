module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.HereditarilyParacompactSpace
public import PiBase.Properties.HasPointWithUniqueNeighborhood
public import PiBase.Properties.CountablyInfinite
public import PiBase.Properties.CountablyManySelfMaps
public import PiBase.Properties.FixedPointProperty
public import PiBase.Properties.MeagerSpace
public import PiBase.Properties.HasDispersionPoint
public import PiBase.Properties.SemiregularSpace
public import PiBase.Spaces.RationalFocalPoint

/-!
# Traits of `RationalFocalPoint` (S000050)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.RationalFocalPoint

/-- The focal point `∞` of `RationalFocalPoint`. -/
def inf : RationalFocalPoint := WithTopology.toTopology _ none

/-- The inclusion `ℚ → RationalFocalPoint`. -/
def e (q : ℚ) : RationalFocalPoint := WithTopology.toTopology _ (some q)

instance : Countable RationalFocalPoint := Countable.of_equiv _ (WithTopology.equiv _ _).symm

theorem isOpen_gen_iff {t : Set (Option ℚ)} :
    IsOpen[generateFrom
      {S | ∃ V : Set ℚ, IsOpen V ∧ S = {x : (Option ℚ) | ∃ q ∈ V, x = some q}}] t ↔
      t = univ ∨ (none ∉ t ∧ IsOpen (some ⁻¹' t)) := by
  constructor
  · intro h
    induction h with
    | basic s hs =>
      obtain ⟨V, hV, rfl⟩ := hs
      exact .inr ⟨by simp, by convert hV; ext; simp⟩
    | univ => exact .inl rfl
    | inter s t _ _ ihs iht =>
      rcases ihs with rfl | ⟨hs1, hs2⟩
      · simpa using iht
      rcases iht with rfl | ⟨ht1, ht2⟩
      · simpa using Or.inr ⟨hs1, hs2⟩
      exact .inr ⟨fun h ↦ hs1 h.1, hs2.inter ht2⟩
    | sUnion S _ ih =>
      by_cases h : univ ∈ S
      · exact .inl (eq_univ_of_univ_subset (subset_sUnion_of_mem h))
      have H (s) (hs : s ∈ S) := (ih s hs).resolve_left (ne_of_mem_of_not_mem hs h)
      refine .inr ⟨fun ⟨s, hs, hn⟩ ↦ (H s hs).1 hn, ?_⟩
      rw [preimage_sUnion]
      exact isOpen_biUnion fun s hs ↦ (H s hs).2
  · rintro (rfl | ⟨h1, h2⟩)
    · exact @isOpen_univ _ (generateFrom _)
    · refine .basic _ ⟨_, h2, ?_⟩
      ext x
      cases x <;> simp [h1]

/-- Open sets of `RationalFocalPoint`. -/
theorem isOpen_iff {s : Set RationalFocalPoint} :
    IsOpen s ↔ s = univ ∨ (inf ∉ s ∧ IsOpen (e ⁻¹' s)) := by
  rw [WithTopology.isOpen_iff, isOpen_gen_iff, ← preimage_univ,
    (WithTopology.toTopology_surjective _).preimage_injective.eq_iff]
  rfl

theorem eq_univ_of_isOpen {s : Set RationalFocalPoint} (hs : IsOpen s) (h : inf ∈ s) :
    s = univ :=
  (isOpen_iff.1 hs).resolve_right fun h' ↦ h'.1 h

theorem eq_inf_or (x : RationalFocalPoint) : x = inf ∨ ∃ q, x = e q := by
  obtain ⟨_ | q⟩ := x
  · exact .inl rfl
  · exact .inr ⟨q, rfl⟩

theorem e_injective : Function.Injective e := fun a b h ↦ by
  simpa [e, WithTopology.toTopology_inj] using h

@[simp] theorem e_ne_inf (q : ℚ) : e q ≠ inf := by simp [e, inf]

@[simp] theorem inf_ne_e (q : ℚ) : inf ≠ e q := (e_ne_inf q).symm

@[simp] theorem e_inj {a b : ℚ} : e a = e b ↔ a = b := e_injective.eq_iff

theorem continuous_e : Continuous e :=
  continuous_def.2 fun _ hs ↦ (isOpen_iff.1 hs).elim (fun h ↦ h ▸ isOpen_univ) And.right

theorem isOpenEmbedding_e : IsOpenEmbedding e := by
  refine .of_continuous_injective_isOpenMap continuous_e e_injective fun V hV ↦ ?_
  exact isOpen_iff.2 (.inr ⟨by simp, by rwa [e_injective.preimage_image]⟩)

theorem nhds_inf : 𝓝 inf = ⊤ :=
  le_antisymm le_top (le_nhds_iff.2 fun _ hs ho ↦ mem_top.2 (eq_univ_of_isOpen ho hs))

theorem specializes_inf (x : RationalFocalPoint) : x ⤳ inf := by
  rw [specializes_iff_nhds, nhds_inf]; exact le_top

theorem inf_specializes_iff {y : RationalFocalPoint} : inf ⤳ y ↔ y = inf := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ specializes_rfl⟩
  rcases eq_inf_or y with rfl | ⟨q, rfl⟩
  · rfl
  · obtain ⟨r, hr⟩ := (specializes_iff_forall_open.1 h) _ isOpenEmbedding_e.isOpen_range ⟨q, rfl⟩
    exact absurd hr (e_ne_inf r)

/-- The map sending `e q` to `q` (and `∞` to `0`). -/
def k (x : RationalFocalPoint) : ℚ := x.ofTopology.getD 0

@[simp] theorem k_e (q : ℚ) : k (e q) = q := rfl

/-- A subset avoiding `∞` embeds into `ℚ`. -/
theorem isEmbedding_k_comp {S : Set RationalFocalPoint} (hS : inf ∉ S) :
    IsEmbedding (fun x : S ↦ k x) := by
  have h : e ∘ (fun x : S ↦ k x) = Subtype.val := by
    funext ⟨x, hx⟩
    rcases eq_inf_or x with rfl | ⟨q, rfl⟩
    · exact absurd hx hS
    · rfl
  refine ⟨isOpenEmbedding_e.isInducing.of_comp_iff.1 (by rw [h]; exact IsInducing.subtypeVal), ?_⟩
  exact .of_comp (f := e) (by rw [h]; exact Subtype.val_injective)

theorem isCompact_of_mem {S : Set RationalFocalPoint} (hS : inf ∈ S) : IsCompact S := by
  refine isCompact_of_finite_subcover fun U hU hsU ↦ ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hsU hS)
  exact ⟨{i}, by simp [eq_univ_of_isOpen (hU i) hi]⟩

theorem not_isOpen_singleton_rat (q : ℚ) : ¬IsOpen ({q} : Set ℚ) := not_isOpen_singleton q

/-- S000050 has P000010. -/
@[pibase_trait]
theorem semiregularSpace : SemiregularSpace RationalFocalPoint := by
  refine ⟨{V | ∃ s : Set RationalFocalPoint, V = interior (closure s)}, ?_, ?_⟩
  · refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun a u hau hu ↦ ?_
    · rintro _ ⟨s, rfl⟩
      exact isOpen_interior
    rcases eq_inf_or a with rfl | ⟨q, rfl⟩
    · exact ⟨univ, ⟨univ, by simp⟩, trivial, (eq_univ_of_isOpen hu hau).ge⟩
    have hmem : e ⁻¹' u ∩ Metric.ball q 1 ∈ 𝓝 q :=
      inter_mem ((hu.preimage continuous_e).mem_nhds hau) (Metric.ball_mem_nhds q one_pos)
    obtain ⟨C, hC, hCc, hCu⟩ := exists_mem_nhds_isClosed_subset hmem
    have hq1 : q + 1 ∉ C := fun h ↦ by
      have := (hCu h).2
      simp [Metric.mem_ball] at this
    refine ⟨interior (closure (e '' interior C)), ⟨_, rfl⟩,
      (isOpenEmbedding_e.isOpenMap _ isOpen_interior).subset_interior_closure
        (mem_image_of_mem _ (mem_interior_iff_mem_nhds.2 hC)), ?_⟩
    have hT : IsClosed (e '' Cᶜ)ᶜ :=
      (isOpenEmbedding_e.isOpenMap _ hCc.isOpen_compl).isClosed_compl
    have hsub : closure (e '' interior C) ⊆ (e '' Cᶜ)ᶜ := by
      refine closure_minimal ?_ hT
      rintro _ ⟨r, hr, rfl⟩ ⟨r', hr', h⟩
      exact hr' (e_injective h ▸ interior_subset hr)
    intro x hx
    have hx' := interior_mono hsub hx
    have hinf : inf ∉ interior (e '' Cᶜ)ᶜ := fun h ↦ by
      have := eq_univ_of_isOpen isOpen_interior h ▸ mem_univ (e (q + 1))
      exact interior_subset this ⟨q + 1, hq1, rfl⟩
    rcases eq_inf_or x with rfl | ⟨r, rfl⟩
    · exact absurd hx' hinf
    · have hr := interior_subset hx'
      by_contra hru
      exact hr ⟨r, fun hrC ↦ hru (hCu hrC).1, rfl⟩
  · rintro _ ⟨s, rfl⟩
    exact interior_closure_idem

/-- S000050 has P000014. -/
@[pibase_trait]
theorem completelyNormalSpace : CompletelyNormalSpace RationalFocalPoint := by
  refine completelyNormalSpace_iff_forall_normalSpace.2 fun S ↦ ?_
  by_cases hS : inf ∈ S
  · refine ⟨fun s t hs ht hst ↦ ?_⟩
    have hmem {s : Set S} (hs : IsClosed s) (hne : s.Nonempty) : ⟨inf, hS⟩ ∈ s := by
      obtain ⟨x, hx⟩ := hne
      exact ((subtype_specializes_iff x ⟨inf, hS⟩).2 (specializes_inf x)).mem_closed hs hx
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · exact .empty_left _
    rcases t.eq_empty_or_nonempty with rfl | ht'
    · exact .empty_right _
    exact absurd hst (not_disjoint_iff.2 ⟨_, hmem hs hs', hmem ht ht'⟩)
  · have := (isEmbedding_k_comp hS).completelyNormalSpace
    infer_instance

/-- S000050 has P000027. -/
@[pibase_trait]
theorem secondCountableTopology : SecondCountableTopology RationalFocalPoint := by
  refine IsTopologicalBasis.secondCountableTopology
    (b := insert univ ((e '' ·) '' countableBasis ℚ)) ?_
    (((countable_countableBasis ℚ).image _).insert _)
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun a u ha hu ↦ ?_
  · rintro _ (rfl | ⟨b, hb, rfl⟩)
    · exact isOpen_univ
    · exact isOpenEmbedding_e.isOpenMap _ (isOpen_of_mem_countableBasis hb)
  rcases eq_inf_or a with rfl | ⟨q, rfl⟩
  · exact ⟨univ, mem_insert _ _, trivial, (eq_univ_of_isOpen hu ha).ge⟩
  · obtain ⟨b, hb, hqb, hbu⟩ := (isBasis_countableBasis ℚ).exists_subset_of_mem_open
      (a := q) ha (hu.preimage continuous_e)
    exact ⟨e '' b, mem_insert_of_mem _ ⟨b, hb, rfl⟩, mem_image_of_mem _ hqb,
      image_subset_iff.2 hbu⟩

/-- S000050 has P000041 false. -/
@[pibase_trait]
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace RationalFocalPoint := by
  intro _
  set C := connectedComponentIn (range e) (e 0)
  have hCo : IsOpen C := isOpenEmbedding_e.isOpen_range.connectedComponentIn
  have hCr : C ⊆ range e := connectedComponentIn_subset _ _
  have hpre : IsPreconnected (e ⁻¹' C) := by
    rw [← isOpenEmbedding_e.isInducing.isPreconnected_image, image_preimage_eq_of_subset hCr]
    exact isPreconnected_connectedComponentIn
  have h0 : (0 : ℚ) ∈ e ⁻¹' C := mem_connectedComponentIn ⟨0, rfl⟩
  have : e ⁻¹' C = {0} :=
    (hpre.subsingleton).eq_singleton_of_mem h0
  exact not_isOpen_singleton_rat 0 (this ▸ hCo.preimage continuous_e)

/-- S000050 has P000045. -/
@[pibase_trait]
theorem hasDispersionPoint : HasDispersionPoint RationalFocalPoint where
  isPreconnected_univ := by
    rintro u v hu hv hcov ⟨x, -, hxu⟩ ⟨y, -, hyv⟩
    rcases hcov (mem_univ inf) with h | h
    · exact ⟨y, trivial, by rw [eq_univ_of_isOpen hu h]; trivial, hyv⟩
    · exact ⟨x, trivial, hxu, by rw [eq_univ_of_isOpen hv h]; trivial⟩
  exists_dispersionPoint := by
    refine ⟨inf, ⟨fun t _ ht ↦ ?_⟩⟩
    have hj := isEmbedding_k_comp (S := {inf}ᶜ) (by simp)
    have := (ht.image _ hj.continuous.continuousOn).subsingleton
    exact (this.preimage hj.injective).anti (subset_preimage_image _ _)

/-- S000050 has P000056. -/
@[pibase_trait]
theorem meagerSpace : MeagerSpace RationalFocalPoint := by
  refine ⟨IsMeagre.mono (s := ⋃ q, {inf, e q}) (fun x _ ↦ ?_) (isMeagre_iUnion fun q ↦ ?_)⟩
  · rcases eq_inf_or x with rfl | ⟨q, rfl⟩
    · exact mem_iUnion.2 ⟨0, mem_insert _ _⟩
    · exact mem_iUnion.2 ⟨q, by simp⟩
  refine IsNowhereDense.isMeagre ?_
  have hc : IsClosed ({inf, e q} : Set RationalFocalPoint) := by
    refine isOpen_compl_iff.1 (isOpen_iff.2 (.inr ⟨by simp, ?_⟩))
    convert isOpen_compl_singleton (x := q) using 1
    ext r
    simp
  rw [hc.isNowhereDense_iff, ← subset_empty_iff]
  intro x hx
  set O := interior ({inf, e q} : Set RationalFocalPoint)
  have hO : IsOpen O := isOpen_interior
  have hinf : inf ∉ O := fun h ↦ by
    have := interior_subset ((eq_univ_of_isOpen hO h) ▸ mem_univ (e (q + 1)) : e (q + 1) ∈ O)
    simp at this
  have hsub : e ⁻¹' O ⊆ {q} := fun r hr ↦ by
    simpa using interior_subset hr
  rcases eq_inf_or x with rfl | ⟨r, rfl⟩
  · exact hinf hx
  · have : e ⁻¹' O = {q} := Set.Nonempty.subset_singleton_iff (s := e ⁻¹' O) ⟨r, hx⟩ |>.1 hsub
    exact not_isOpen_singleton_rat q (this ▸ hO.preimage continuous_e)

/-- S000050 has P000089. -/
@[pibase_trait]
theorem fixedPointProperty : FixedPointProperty RationalFocalPoint := by
  refine ⟨fun f ↦ ?_⟩
  rcases eq_inf_or (f inf) with h | ⟨q, hfq⟩
  · exact ⟨inf, h⟩
  refine ⟨e q, ?_⟩
  have key {O : Set RationalFocalPoint} (hO : IsOpen O) (hq : e q ∈ O) : f (e q) ∈ O := by
    have : f ⁻¹' O = univ := eq_univ_of_isOpen (hO.preimage f.continuous) (by simpa [hfq])
    have h2 : e q ∈ f ⁻¹' O := this ▸ mem_univ _
    exact h2
  rcases eq_inf_or (f (e q)) with h | ⟨r, hr⟩
  · obtain ⟨r, hr⟩ := key isOpenEmbedding_e.isOpen_range ⟨q, rfl⟩
    exact absurd (hr.trans h) (e_ne_inf r)
  · by_contra hne
    have hrq : q ≠ r := fun h ↦ hne (hr.trans (h ▸ rfl))
    obtain ⟨r', hr', h⟩ := key (isOpenEmbedding_e.isOpenMap _ (isOpen_compl_singleton (x := r)))
      ⟨q, hrq, rfl⟩
    exact hr' (e_injective (h.trans hr))

/-- S000050 has P000130 false. -/
@[pibase_trait]
theorem not_locallyCompactSpace : ¬LocallyCompactSpace RationalFocalPoint := by
  intro _
  have := isOpenEmbedding_e.locallyCompactSpace
  obtain ⟨s, hs, hx⟩ := WeaklyLocallyCompactSpace.exists_compact_mem_nhds (0 : ℚ)
  rw [← mem_interior_iff_mem_nhds, Rat.interior_compact_eq_empty hs] at hx
  exact hx

/-- S000050 has P000138 false. -/
@[pibase_trait]
theorem not_countablyManySelfMaps : ¬CountablyManySelfMaps RationalFocalPoint := by
  classical
  rintro ⟨h⟩
  let g (r : ℝ) (x : RationalFocalPoint) : RationalFocalPoint :=
    match x.ofTopology with
    | none => inf
    | some q => if (q : ℝ) < r then e 0 else inf
  have hg (r : ℝ) : Continuous (g r) := by
    refine continuous_def.2 fun s hs ↦ ?_
    rcases isOpen_iff.1 hs with rfl | ⟨hinf, -⟩
    · simp
    refine isOpen_iff.2 (.inr ⟨hinf, ?_⟩)
    by_cases h0 : e 0 ∈ s
    · convert isOpen_lt Rat.continuous_coe_real
        (continuous_const : Continuous fun _ : ℚ ↦ r) using 1
      ext q
      by_cases hq : (q : ℝ) < r <;> simp [g, e, hq, hinf]
      simpa [e] using h0
    · convert isOpen_empty
      ext q
      by_cases hq : (q : ℝ) < r <;> simp [g, e, hq, hinf]
      simpa [e] using h0
  let F (r : ℝ) : C(RationalFocalPoint, RationalFocalPoint) := ⟨g r, hg r⟩
  have hlt {r r' : ℝ} (hr : r < r') : F r ≠ F r' := fun H ↦ by
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hr
    have := congrArg (fun f : C(RationalFocalPoint, RationalFocalPoint) ↦ f (e q)) H
    simp [F, g, e, hq.not_gt, hq'] at this
    exact inf_ne_e 0 this
  have hF : Function.Injective F := fun r r' H ↦ by
    rcases lt_trichotomy r r' with h | h | h
    · exact absurd H (hlt h)
    · exact h
    · exact absurd H.symm (hlt h)
  exact not_countable_univ (α := ℝ) (@Set.countable_univ ℝ hF.countable)

/-- S000050 has P000181. -/
@[pibase_trait]
theorem countablyInfinite : CountablyInfinite RationalFocalPoint where

/-- S000050 has P000192. -/
@[pibase_trait]
theorem quasiSober : QuasiSober RationalFocalPoint := by
  refine ⟨fun {S} hS hSc ↦ ?_⟩
  by_cases h : ∃ a, e a ∈ S
  · obtain ⟨a, ha⟩ := h
    refine ⟨e a, isGenericPoint_iff_specializes.2 fun y ↦ ⟨fun h ↦ h.mem_closed hSc ha,
      fun hy ↦ specializes_iff_forall_open.2 fun s hs hys ↦ ?_⟩⟩
    rcases isOpen_iff.1 hs with rfl | ⟨hinf, hso⟩
    · trivial
    rcases eq_inf_or y with rfl | ⟨b, rfl⟩
    · exact absurd hys hinf
    by_cases hab : a = b
    · exact hab ▸ hys
    obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hab
    obtain ⟨z, -, ⟨u, hu, rfl⟩, ⟨v, hv, hvu⟩⟩ := hS.2 (e '' U) (e '' (V ∩ e ⁻¹' s))
      (isOpenEmbedding_e.isOpenMap _ hU) (isOpenEmbedding_e.isOpenMap _ (hV.inter hso))
      ⟨_, ha, mem_image_of_mem _ haU⟩ ⟨_, hy, mem_image_of_mem _ ⟨hbV, hys⟩⟩
    cases e_injective hvu
    exact absurd (hUV.notMem_of_mem_left hu) (not_not.2 hv.1)
  · push Not at h
    obtain ⟨x, hx⟩ := hS.nonempty
    have hS' : ∀ y, y ∈ S ↔ y = inf := fun y ↦ by
      rcases eq_inf_or y with rfl | ⟨b, rfl⟩
      · rcases eq_inf_or x with rfl | ⟨c, rfl⟩
        · simpa using hx
        · exact absurd hx (h c)
      · simpa using h b
    exact ⟨inf, isGenericPoint_iff_specializes.2 fun y ↦ by rw [inf_specializes_iff, hS']⟩

/-- S000050 has P000202. -/
@[pibase_trait]
theorem hasPointWithUniqueNeighborhood : HasPointWithUniqueNeighborhood RationalFocalPoint :=
  ⟨inf, nhds_inf⟩

/-- S000050 has P000216. -/
@[pibase_trait]
theorem hereditarilyParacompactSpace : HereditarilyParacompactSpace RationalFocalPoint := by
  refine ⟨fun S ↦ ?_⟩
  by_cases hS : inf ∈ S
  · have := isCompact_iff_compactSpace.1 (isCompact_of_mem hS)
    infer_instance
  · have := (isEmbedding_k_comp hS).metrizableSpace
    let := TopologicalSpace.metrizableSpaceMetric S
    infer_instance

end PiBase.RationalFocalPoint
