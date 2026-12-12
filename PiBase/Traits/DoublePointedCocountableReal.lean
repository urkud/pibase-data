module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.SemilocallySimplyConnectedSpace
public import PiBase.Properties.StronglyChoquetSpace
public import PiBase.Properties.SigmaConnectedSpace
public import PiBase.Properties.RadialSpace
public import PiBase.Properties.PseudonormalSpace
public import PiBase.Properties.StrategicRothbergerSpace
public import PiBase.Properties.PSpace
public import PiBase.Properties.AnticompactSpace
public import PiBase.Properties.HomogeneousSpace
public import PiBase.Properties.SigmaRelativelyCompactSpace
public import PiBase.Properties.CardinalityEqContinuum
public import PiBase.Properties.PrepathConnectedSpace
public import PiBase.Properties.CountablyMetacompactSpace
public import PiBase.Spaces.DoublePointedCocountableReal
public import PiBase.Lemmas.CountableComplement
public import PiBase.Lemmas.Transfinite

/-!
# Traits of `DoublePointedCocountableReal` (S000018)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.DoublePointedCocountableReal

open scoped Cardinal

local notation "DP" => DoublePointedCocountableReal

/-! ### Basic API -/

theorem isOpen_cocountable_iff {s : Set CocountableReal} : IsOpen s ↔ s = ∅ ∨ sᶜ.Countable := by
  rw [WithTopology.isOpen_iff]
  change (_ = ∅ ∨ _) ↔ _
  rw [← preimage_compl, WithTopology.preimage_toTopology, WithTopology.preimage_toTopology,
    image_eq_empty]
  exact or_congr Iff.rfl ⟨countable_of_injective_of_countable_image
    (WithTopology.ofTopology_injective _).injOn, fun h ↦ h.image _⟩

theorem isClosed_of_countable {t : Set CocountableReal} (ht : t.Countable) : IsClosed t := by
  rw [← isOpen_compl_iff, isOpen_cocountable_iff, compl_compl]
  exact Or.inr ht

instance : T1Space CocountableReal := ⟨fun x ↦ isClosed_of_countable (countable_singleton x)⟩

theorem isInducing_fst : IsInducing (Prod.fst : DP → CocountableReal) := by
  refine ⟨?_⟩
  rw [instTopologicalSpaceProd, IndiscreteTopology.eq_top (α := IndiscreteTwoPoint),
    induced_top, inf_top_eq]

theorem continuous_of_fst {Y : Type*} [TopologicalSpace Y] {f : Y → DP}
    (hf : Continuous (Prod.fst ∘ f)) : Continuous f :=
  isInducing_fst.continuous_iff.2 hf

theorem isOpen_iff {s : Set DP} :
    IsOpen s ↔ ∃ t : Set CocountableReal, (t = ∅ ∨ tᶜ.Countable) ∧ Prod.fst ⁻¹' t = s := by
  rw [isInducing_fst.isOpen_iff]
  simp only [isOpen_cocountable_iff]

theorem countable_preimage {t : Set CocountableReal} (ht : t.Countable) :
    (Prod.fst ⁻¹' t : Set DP).Countable := by
  rw [← prod_univ]
  exact ht.prod (to_countable _)

theorem countable_compl {U : Set DP} (hU : IsOpen U) (hne : U.Nonempty) : Uᶜ.Countable := by
  obtain ⟨t, ht | ht, rfl⟩ := isOpen_iff.1 hU
  · subst ht; simp at hne
  · rw [← preimage_compl]; exact countable_preimage ht

theorem not_countable_univ : ¬(univ : Set DP).Countable := fun h ↦ by
  have hs : Function.Surjective (fun p : DP ↦ p.1.ofTopology) := fun r ↦
    ⟨(WithTopology.toTopology _ r, WithTopology.toTopology _ 0), rfl⟩
  exact Cardinal.not_countable_real (by
    simpa [image_univ, hs.range_eq] using h.image (fun p : DP ↦ p.1.ofTopology))

/-! ### Covers built from an injective sequence -/

/-- The tail `a '' [n, ∞)` of a sequence. -/
def tail (a : ℕ → CocountableReal) (n : ℕ) : Set CocountableReal := a '' Ici n

/-- The open sets `fst ⁻¹' (tail a n)ᶜ`. -/
def tailCover (a : ℕ → CocountableReal) : Set (Set DP) :=
  range fun n ↦ Prod.fst ⁻¹' (tail a n)ᶜ

theorem isOpenSetCover_tailCover {a : ℕ → CocountableReal} (ha : Function.Injective a) :
    IsOpenSetCover (tailCover a) := by
  refine ⟨?_, eq_univ_of_forall fun p ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact isOpen_iff.2 ⟨_, Or.inr (by rw [compl_compl]; exact (to_countable _).image a), rfl⟩
  · suffices ∃ n, p.1 ∉ tail a n by
      obtain ⟨n, hn⟩ := this
      exact mem_sUnion.2 ⟨_, ⟨n, rfl⟩, hn⟩
    by_contra! h
    obtain ⟨k, -, hk⟩ := h 0
    obtain ⟨k', hk', hk'k⟩ := h (k + 1)
    have := ha (hk'k.trans hk.symm)
    simp only [mem_Ici] at hk'
    omega

theorem exists_bound {a : ℕ → CocountableReal} {𝒱 : Set (Set DP)} (h𝒱 : 𝒱.Finite)
    (hR : Refines 𝒱 (tailCover a)) : ∃ N, ∀ V ∈ 𝒱, ∀ p ∈ V, p.1 ≠ a N := by
  have : ∀ V ∈ 𝒱, ∃ n, V ⊆ Prod.fst ⁻¹' (tail a n)ᶜ := fun V hV ↦ by
    obtain ⟨_, ⟨n, rfl⟩, hVU⟩ := hR V hV
    exact ⟨n, hVU⟩
  choose! g hg using this
  obtain ⟨N, hN⟩ := (h𝒱.image g).bddAbove
  refine ⟨N, fun V hV p hp hpN ↦ hg V hV hp ?_⟩
  rw [hpN]
  exact mem_image_of_mem a (mem_Ici.2 (hN (mem_image_of_mem g hV)))

/-- A set that is covered by finitely many members of every open cover is finite. -/
theorem finite_of_forall_cover {S : Set DP}
    (hS : ∀ 𝒰 : Set (Set DP), IsOpenSetCover 𝒰 → ∃ 𝒱 ⊆ 𝒰, 𝒱.Finite ∧ S ⊆ ⋃₀ 𝒱) :
    S.Finite := by
  by_contra hinf
  have hinf' : (Prod.fst '' S).Infinite := fun h ↦ hinf <|
    (h.prod finite_univ).subset fun p hp ↦ ⟨mem_image_of_mem _ hp, mem_univ _⟩
  let a : ℕ → CocountableReal := fun n ↦ hinf'.natEmbedding _ n
  have ha : Function.Injective a :=
    Subtype.val_injective.comp (hinf'.natEmbedding _).injective
  obtain ⟨𝒱, h𝒱U, h𝒱, hS𝒱⟩ := hS _ (isOpenSetCover_tailCover ha)
  obtain ⟨N, hN⟩ := exists_bound h𝒱 fun V hV ↦ ⟨V, h𝒱U hV, subset_rfl⟩
  obtain ⟨s, hs, hsN⟩ := (hinf'.natEmbedding _ N).2
  obtain ⟨V, hV, hsV⟩ := mem_sUnion.1 (hS𝒱 hs)
  exact hN V hV s hsV hsN

theorem finite_of_isCompact {K : Set DP} (hK : IsCompact K) : K.Finite := by
  refine finite_of_forall_cover fun 𝒰 h𝒰 ↦ ?_
  obtain ⟨b, hb, hbf, hKb⟩ := hK.elim_finite_subcover_image (b := 𝒰) (c := id)
    (fun U hU ↦ h𝒰.1 U hU) (fun x _ ↦ by simpa using (h𝒰.2 ▸ mem_univ x : x ∈ ⋃₀ 𝒰))
  exact ⟨b, hb, hbf, fun x hx ↦ by simpa using hKb hx⟩

/-- Paths in `DP` have constant first coordinate. -/
theorem fst_eq_of_path {a b : DP} (γ : Path a b) (s t : unitInterval) : (γ s).1 = (γ t).1 := by
  have hfin : (range (Prod.fst ∘ γ)).Finite := by
    rw [range_comp]; exact (finite_of_isCompact (isCompact_range γ.continuous)).image _
  have := hfin.to_subtype
  have hc : Continuous (codRestrict (Prod.fst ∘ γ) _ fun x ↦ mem_range_self x) :=
    (continuous_fst.comp γ.continuous).codRestrict _
  simpa using congrArg Subtype.val (hc.isConst_of_preconnectedSpace s t)

/-! ### Traits -/

/-- S000018 has P000002 false. -/
@[pibase_trait]
theorem not_t1Space : ¬T1Space DoublePointedCocountableReal := by
  intro _
  have h : Inseparable
      ((WithTopology.toTopology _ 0, WithTopology.toTopology _ 0) : DP)
      (WithTopology.toTopology _ 0, WithTopology.toTopology _ 1) :=
    isInducing_fst.inseparable_iff.1 Inseparable.rfl
  have := h.eq
  simp only [Prod.ext_iff, WithTopology.toTopology_inj, true_and] at this
  exact absurd this (by decide)

/-- S000018 has P000026 false. -/
@[pibase_trait]
theorem not_separableSpace : ¬TopologicalSpace.SeparableSpace DoublePointedCocountableReal := by
  rintro ⟨D, hDc, hD⟩
  have hcl : closure D ⊆ Prod.fst ⁻¹' (Prod.fst '' D) :=
    closure_minimal (subset_preimage_image _ _)
      ((isClosed_of_countable (hDc.image _)).preimage continuous_fst)
  exact not_countable_univ <| (countable_preimage (hDc.image _)).mono (hD.closure_eq ▸ hcl)

/-- S000018 has P000033 false. -/
@[pibase_trait]
theorem not_countablyMetacompactSpace :
    ¬CountablyMetacompactSpace DoublePointedCocountableReal := by
  rintro ⟨h⟩
  let a : ℕ → CocountableReal := fun k ↦ WithTopology.toTopology _ (k : ℝ)
  have ha : Function.Injective a := fun m n hmn ↦ by
    simpa [a, WithTopology.toTopology_inj] using hmn
  obtain ⟨𝒱, h𝒱, hR, hpf⟩ := h _ (isOpenSetCover_tailCover ha) (countable_range _)
  let q : ℕ → DP := fun k ↦ (a k, WithTopology.toTopology _ 0)
  have hex : ∀ k, ∃ V ∈ 𝒱, q k ∈ V := fun k ↦ by
    simpa using (h𝒱.2.symm ▸ mem_univ (q k) : q k ∈ ⋃₀ 𝒱)
  choose V hV hqV using hex
  obtain ⟨z, hz⟩ := nonempty_iInter_of_countable_compl (fun _ ↦ countable_compl)
    not_countable_univ (fun k ↦ h𝒱.1 _ (hV k)) fun k ↦ ⟨_, hqV k⟩
  have hfin : (range V).Finite := (hpf z).subset <| by
    rintro _ ⟨k, rfl⟩
    exact ⟨hV k, mem_iInter.1 hz k⟩
  obtain ⟨N, hN⟩ := exists_bound hfin fun _ ⟨k, hk⟩ ↦ hk ▸ hR _ (hV k)
  exact hN _ ⟨N, rfl⟩ _ (hqV N) rfl

/-- S000018 has P000037 false. -/
@[pibase_trait]
theorem not_prepathConnectedSpace : ¬PrepathConnectedSpace DoublePointedCocountableReal := by
  rintro ⟨h⟩
  obtain ⟨γ⟩ := h (WithTopology.toTopology _ 0, WithTopology.toTopology _ 0)
    (WithTopology.toTopology _ 1, WithTopology.toTopology _ 0)
  have := fst_eq_of_path γ 0 1
  simp at this

/-- S000018 has P000039. -/
@[pibase_trait]
theorem preirreducibleSpace : PreirreducibleSpace DoublePointedCocountableReal :=
  preirreducibleSpace_of_countable_compl (fun _ ↦ countable_compl) not_countable_univ

/-- S000018 has P000065. -/
@[pibase_trait]
theorem cardinalityEqContinuum : CardinalityEqContinuum DoublePointedCocountableReal := by
  refine ⟨?_⟩
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id,
    Cardinal.mk_congr (WithTopology.equiv _ _), Cardinal.mk_congr (WithTopology.equiv _ _),
    Cardinal.mk_real, Cardinal.mk_fin]
  simp

/-- S000018 has P000071 false. -/
@[pibase_trait]
theorem not_sigmaRelativelyCompactSpace :
    ¬SigmaRelativelyCompactSpace DoublePointedCocountableReal := by
  rintro ⟨R, hU, hR⟩
  refine not_countable_univ (hU ▸ countable_iUnion fun n ↦ ?_)
  exact (finite_of_forall_cover (hR n)).countable

/-- S000018 has P000086. -/
@[pibase_trait]
theorem homogeneousSpace : HomogeneousSpace DoublePointedCocountableReal := by
  have hc : ∀ e : CocountableReal ≃ CocountableReal, Continuous e := fun e ↦ by
    refine continuous_def.2 fun U hU ↦ ?_
    rcases isOpen_cocountable_iff.1 hU with rfl | hU
    · simp
    · exact isOpen_cocountable_iff.2 (Or.inr (by
        rw [← preimage_compl]; exact hU.preimage e.injective))
  refine ⟨fun a b ↦ ?_⟩
  let e := (Equiv.swap a.1 b.1).prodCongr (Equiv.swap a.2 b.2)
  refine ⟨⟨e, continuous_of_fst ((hc _).comp continuous_fst),
    continuous_of_fst ((hc (Equiv.swap a.1 b.1).symm).comp continuous_fst)⟩, ?_⟩
  exact Prod.ext (by simp [e]) (by simp [e])

/-- S000018 has P000131. -/
@[pibase_trait]
theorem hereditarilyLindelofSpace : HereditarilyLindelofSpace DoublePointedCocountableReal :=
  hereditarilyLindelofSpace_of_countable_compl fun _ ↦ countable_compl

/-- S000018 has P000135. -/
@[pibase_trait]
theorem r0Space : R0Space DoublePointedCocountableReal :=
  ⟨⟨fun _ _ h ↦ isInducing_fst.specializes_iff.1 (isInducing_fst.specializes_iff.2 h).symm⟩⟩

/-- S000018 has P000136. -/
@[pibase_trait]
theorem anticompactSpace : AnticompactSpace DoublePointedCocountableReal :=
  ⟨fun _ hK ↦ finite_of_isCompact hK⟩

/-- S000018 has P000147. -/
@[pibase_trait]
theorem pSpace : PSpace DoublePointedCocountableReal := by
  refine ⟨fun U hU ↦ ?_⟩
  choose t ht htU using fun n ↦ isOpen_iff.1 (hU n)
  refine isOpen_iff.2 ⟨⋂ n, t n, ?_, by simp only [preimage_iInter, htU]⟩
  by_cases h : ∃ n, t n = ∅
  · obtain ⟨n, hn⟩ := h
    exact Or.inl (eq_empty_of_subset_empty (hn ▸ iInter_subset t n))
  · push Not at h
    rw [compl_iInter]
    exact Or.inr (countable_iUnion fun n ↦ (ht n).resolve_left (h n).ne_empty)

/-- S000018 has P000151. -/
@[pibase_trait]
theorem strategicRothbergerSpace : StrategicRothbergerSpace DoublePointedCocountableReal :=
  strategicRothbergerSpace_of_countable_compl fun _ ↦ countable_compl

/-- S000018 has P000165 false. -/
@[pibase_trait]
theorem not_pseudonormalSpace : ¬PseudonormalSpace DoublePointedCocountableReal := by
  rintro ⟨h⟩
  let c₀ : CocountableReal := WithTopology.toTopology _ 0
  let c₁ : CocountableReal := WithTopology.toTopology _ 1
  have h01 : c₀ ≠ c₁ := by simp [c₀, c₁]
  obtain ⟨V, hV, hHV, hVU⟩ := h (Prod.fst ⁻¹' {c₀}) (Prod.fst ⁻¹' {c₁}ᶜ)
    (countable_preimage (countable_singleton _)) (isClosed_singleton.preimage continuous_fst)
    (isOpen_compl_singleton.preimage continuous_fst) fun p hp ↦ by
      simp only [mem_preimage, mem_singleton_iff] at hp ⊢; rw [hp]; exact h01
  have : IrreducibleSpace DP :=
    { toPreirreducibleSpace := preirreducibleSpace, toNonempty := inferInstance }
  have hd := hV.dense ⟨(c₀, WithTopology.toTopology _ 0), hHV rfl⟩
  have := hVU (hd.closure_eq ▸ mem_univ ((c₁, WithTopology.toTopology _ 0) : DP))
  exact this rfl

/-- S000018 has P000172. -/
@[pibase_trait]
theorem radialSpace : RadialSpace DoublePointedCocountableReal := by
  refine ⟨fun A p hp ↦ ?_⟩
  rw [isInducing_fst.closure_eq_preimage_closure_image] at hp
  by_cases hA : (Prod.fst '' A).Countable
  · rw [(isClosed_of_countable hA).closure_eq] at hp
    obtain ⟨a, ha, hap⟩ := hp
    have hin : Inseparable a p := isInducing_fst.inseparable_iff.1 (by rw [hap])
    obtain ⟨ι, i1, i2, i3, i4, s, hs, hst⟩ := exists_transfinite_of_seq.{0}
      (u' := fun _ : ℕ ↦ a) (p := p) (tendsto_const_nhds.mono_right hin.nhds_eq.le)
    exact ⟨ι, i1, i2, i3, i4, s, fun i ↦ by obtain ⟨n, hn⟩ := hs i; exact hn ▸ ha, hst⟩
  · let W := (Cardinal.aleph.{0} 1).ord.ToType
    have : NoMaxOrder W := Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 1)
    have : Nonempty W := by
      rw [Ordinal.nonempty_toType_iff]; exact Cardinal.isRegular_aleph_one.ord_pos.ne'
    have hbdd : ∀ S : Set W, S.Countable → BddAbove S := fun S h ↦ by
      by_contra hb
      have hc : IsCofinal S := fun a ↦ by
        rw [not_bddAbove_iff] at hb
        obtain ⟨b, hb, hab⟩ := hb a
        exact ⟨b, hb, hab.le⟩
      have h1 := Order.cof_le hc
      rw [Ordinal.cof_toType, Cardinal.isRegular_aleph_one.cof_ord] at h1
      exact absurd (h1.trans h.le_aleph0) (by simp)
    obtain ⟨e⟩ : Nonempty (W ↪ Prod.fst '' A) := by
      rw [← Cardinal.le_def]
      simp only [W, Cardinal.mk_toType, Cardinal.card_ord]
      rw [← Cardinal.le_aleph0_iff_set_countable, not_le] at hA
      simpa using Order.succ_le_of_lt hA
    have hex : ∀ i, ∃ x ∈ A, x.1 = e i := fun i ↦ (e i).2
    choose s hsA hs using hex
    have hinj : Function.Injective s := fun i j hij ↦
      e.injective (Subtype.ext ((hs i).symm.trans ((congrArg Prod.fst hij).trans (hs j))))
    refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, s, hsA, ?_⟩
    refine (nhds_basis_opens p).tendsto_right_iff.2 fun U ⟨hpU, hU⟩ ↦ ?_
    obtain ⟨b, hb⟩ := hbdd _ ((countable_compl hU ⟨p, hpU⟩).preimage hinj)
    obtain ⟨c, hc⟩ := exists_gt b
    refine eventually_atTop.2 ⟨c, fun i hi ↦ ?_⟩
    by_contra h
    exact absurd (hb h) (not_le.2 (hc.trans_le hi))

/-- S000018 has P000189. -/
@[pibase_trait]
theorem sigmaConnectedSpace : SigmaConnectedSpace DoublePointedCocountableReal :=
  ⟨subsingleton_of_countable_compl (fun _ ↦ countable_compl) not_countable_univ⟩

/-- S000018 has P000206. -/
@[pibase_trait]
theorem stronglyChoquetSpace : StronglyChoquetSpace DoublePointedCocountableReal :=
  stronglyChoquetSpace_of_countable_compl (fun _ ↦ countable_compl) not_countable_univ

/-- S000018 has P000229. -/
@[pibase_trait]
theorem semilocallySimplyConnectedSpace :
    SemilocallySimplyConnectedSpace DoublePointedCocountableReal := by
  classical
  refine ⟨fun x ↦ ⟨univ, univ_mem, fun γ _ ↦ ⟨?_⟩⟩⟩
  refine
    { toFun := fun p ↦ if p.1 = 1 then x else γ p.2
      continuous_toFun := continuous_of_fst ?_
      map_zero_left := fun t ↦ by simp
      map_one_left := fun t ↦ by simp
      prop' := fun s t ht ↦ ?_ }
  · have : (Prod.fst ∘ fun p : unitInterval × unitInterval ↦ if p.1 = 1 then x else γ p.2) =
        fun _ ↦ x.1 := by
      funext p
      simp only [Function.comp_apply]
      split_ifs
      · rfl
      · simpa using fst_eq_of_path γ p.2 0
    rw [this]; exact continuous_const
  · rcases ht with rfl | rfl <;> simp

end PiBase.DoublePointedCocountableReal
