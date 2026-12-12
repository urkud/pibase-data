module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.TorontoSpace
public import PiBase.Properties.StronglyChoquetSpace
public import PiBase.Properties.SigmaConnectedSpace
public import PiBase.Properties.RadialSpace
public import PiBase.Properties.CountableSetsDiscrete
public import PiBase.Properties.StrategicRothbergerSpace
public import PiBase.Properties.DoorSpace
public import PiBase.Properties.HasClosedRetracts
public import PiBase.Properties.FixedPointProperty
public import PiBase.Properties.HomogeneousSpace
public import PiBase.Properties.SigmaRelativelyCompactSpace
public import PiBase.Properties.CardinalityEqContinuum
public import PiBase.Properties.BiconnectedSpace
public import PiBase.Properties.CountablyMetacompactSpace
public import PiBase.Spaces.CocountableReal

/-!
# Traits of `CocountableReal` (S000017)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Function
open scoped Cardinal

namespace PiBase.CocountableReal

local notation "toC" => WithTopology.toTopology (cocountableTopology ℝ)
local notation "ofC" => WithTopology.ofTopology (t := cocountableTopology ℝ)

/-! ### Basic API -/

theorem isOpen_iff' {s : Set CocountableReal} : IsOpen s ↔ s = ∅ ∨ sᶜ.Countable := by
  rw [WithTopology.isOpen_iff]
  change (_ = ∅ ∨ _) ↔ _
  rw [← preimage_compl, WithTopology.preimage_toTopology, WithTopology.preimage_toTopology,
    image_eq_empty]
  refine or_congr_right ⟨fun h ↦ ?_, fun h ↦ h.image _⟩
  have := h.preimage (WithTopology.ofTopology_injective (cocountableTopology ℝ))
  rwa [preimage_image_eq _ (WithTopology.ofTopology_injective _)] at this

theorem isClosed_iff' {s : Set CocountableReal} : IsClosed s ↔ s = univ ∨ s.Countable := by
  rw [← isOpen_compl_iff, isOpen_iff', compl_compl, compl_empty_iff]

theorem isClosed_of_countable {s : Set CocountableReal} (hs : s.Countable) : IsClosed s :=
  isClosed_iff'.2 (Or.inr hs)

theorem isOpen_of_countable_compl {s : Set CocountableReal} (hs : sᶜ.Countable) : IsOpen s :=
  isOpen_iff'.2 (Or.inr hs)

theorem countable_compl_of_isOpen {s : Set CocountableReal} (hs : IsOpen s) {x : CocountableReal}
    (hx : x ∈ s) : sᶜ.Countable :=
  (isOpen_iff'.1 hs).resolve_left (nonempty_of_mem hx).ne_empty

theorem not_countable_preimage {s : Set ℝ} (hs : ¬s.Countable) :
    ¬(ofC ⁻¹' s : Set CocountableReal).Countable := fun h ↦ hs <| by
  simpa [image_preimage_eq _ (WithTopology.ofTopology_surjective _)] using h.image ofC

theorem not_countable_of_mk_eq {s : Set ℝ} (h : #s = 𝔠) : ¬s.Countable := fun hc ↦
  (Cardinal.le_aleph0_iff_set_countable.2 hc).not_gt (h ▸ Cardinal.aleph0_lt_continuum)

theorem not_countable_univ : ¬(univ : Set CocountableReal).Countable :=
  not_countable_preimage (s := univ) (not_countable_of_mk_eq (by simp [Cardinal.mk_real]))

theorem nontrivial_of_not_countable {s : Set CocountableReal} (hs : ¬s.Countable) :
    s.Nontrivial := by
  by_contra h
  exact hs (not_nontrivial_iff.1 h).finite.countable

/-- Uncountable subsets are preirreducible. -/
theorem isPreirreducible_of_not_countable {s : Set CocountableReal} (hs : ¬s.Countable) :
    IsPreirreducible s := by
  rintro u v hu hv ⟨x, -, hxu⟩ ⟨y, -, hyv⟩
  by_contra h
  refine hs (((countable_compl_of_isOpen hu hxu).union
    (countable_compl_of_isOpen hv hyv)).mono fun z hz ↦ ?_)
  by_contra hz'
  simp only [mem_union, mem_compl_iff, not_or, not_not] at hz'
  exact h ⟨z, hz, hz'⟩

/-- A map into `CocountableReal` is continuous if preimages of countable sets are closed. -/
theorem continuous_of_isClosed_preimage {Y : Type*} [TopologicalSpace Y] {f : Y → CocountableReal}
    (hf : ∀ C : Set CocountableReal, C.Countable → IsClosed (f ⁻¹' C)) : Continuous f :=
  continuous_iff_isClosed.2 fun C hC ↦ by
    rcases isClosed_iff'.1 hC with rfl | h
    · simp
    · exact hf C h

theorem continuous_of_injective {Y : Type*} [TopologicalSpace Y]
    (hY : ∀ C : Set Y, C.Countable → IsClosed C) {f : Y → CocountableReal}
    (hf : Injective f) : Continuous f :=
  continuous_of_isClosed_preimage fun _ hC ↦ hY _ (hC.preimage hf)

theorem continuous_of_injective' {f : CocountableReal → CocountableReal} (hf : Injective f) :
    Continuous f :=
  continuous_of_injective (fun _ ↦ isClosed_of_countable) hf

theorem isClosed_of_countable_subtype {Y : Set CocountableReal} {C : Set Y} (hC : C.Countable) :
    IsClosed C := by
  have := (isClosed_of_countable (hC.image Subtype.val))
    |>.preimage (continuous_subtypeVal (p := (· ∈ Y)))
  rwa [Subtype.val_injective.preimage_image] at this

/-- Every bijection of `CocountableReal` is a homeomorphism. -/
noncomputable def homeomorphOfEquiv (e : CocountableReal ≃ CocountableReal) :
    CocountableReal ≃ₜ CocountableReal :=
  { e with
    continuous_toFun := continuous_of_injective' e.injective
    continuous_invFun := continuous_of_injective' e.symm.injective }

/-! ### Traits -/

/-- S000017 has P000033 false. -/
@[pibase_trait]
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace CocountableReal := by
  rintro ⟨h⟩
  let x : ℕ → CocountableReal := fun n ↦ toC n
  have hx : Injective x := fun m n h ↦ by
    simpa [x] using congrArg (WithTopology.ofTopology) h
  let U : ℕ → Set CocountableReal := fun n ↦ (x '' Ici n)ᶜ
  have hU : IsOpenSetCover (range U) := by
    refine ⟨forall_mem_range.2 fun n ↦ isOpen_of_countable_compl ?_, ?_⟩
    · rw [compl_compl]; exact (countable_range x).mono (image_subset_range _ _)
    · refine eq_univ_of_forall fun z ↦ ?_
      by_cases hz : z ∈ range x
      · obtain ⟨k, rfl⟩ := hz
        refine mem_sUnion.2 ⟨U (k + 1), mem_range_self _, ?_⟩
        rintro ⟨j, hj, hjk⟩
        have := hx hjk
        simp only [mem_Ici] at hj
        omega
      · exact mem_sUnion.2 ⟨U 0, mem_range_self _, fun ⟨j, _, hj⟩ ↦ hz ⟨j, hj⟩⟩
  obtain ⟨𝒱, h𝒱, hr, hpf⟩ := h (range U) hU (countable_range U)
  have hex : ∀ n, ∃ V ∈ 𝒱, x n ∈ V := fun n ↦ by
    simpa using (h𝒱.2.symm ▸ mem_univ (x n) : x n ∈ ⋃₀ 𝒱)
  choose V hV𝒱 hxV using hex
  have hev : ∀ n, ∀ᶠ k in atTop, x k ∉ V n := fun n ↦ by
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := hr _ (hV𝒱 n)
    exact eventually_atTop.2 ⟨m, fun k hk hkV ↦ hm hkV (mem_image_of_mem x hk)⟩
  obtain ⟨y, hy⟩ : (⋂ n, V n).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, ← compl_univ_iff, compl_iInter] at hne
    exact not_countable_univ (hne ▸ countable_iUnion fun n ↦
      countable_compl_of_isOpen (h𝒱.1 _ (hV𝒱 n)) (hxV n))
  have hfin : (range V).Finite :=
    (hpf y).subset (forall_mem_range.2 fun n ↦ ⟨hV𝒱 n, mem_iInter.1 hy n⟩)
  have := (eventually_all_finite hfin (p := fun W k ↦ x k ∉ W)).2 (forall_mem_range.2 hev)
  obtain ⟨k, hk⟩ := this.exists
  exact hk _ (mem_range_self k) (hxV k)

/-- S000017 has P000039. -/
@[pibase_trait]
theorem preirreducibleSpace : PreirreducibleSpace CocountableReal :=
  ⟨isPreirreducible_of_not_countable not_countable_univ⟩

/-- S000017 has P000044 false. -/
@[pibase_trait]
theorem not_biconnectedSpace : ¬BiconnectedSpace CocountableReal := by
  intro h
  have hA : ¬(ofC ⁻¹' Iio 0 : Set CocountableReal).Countable :=
    not_countable_preimage (not_countable_of_mk_eq (Cardinal.mk_Iio_real 0))
  have hB : ¬(ofC ⁻¹' Iio 0 : Set CocountableReal)ᶜ.Countable := by
    rw [← preimage_compl, compl_Iio]
    exact not_countable_preimage (not_countable_of_mk_eq (Cardinal.mk_Ici_real 0))
  exact h.not_partition _ _ disjoint_compl_right (union_compl_self _)
    (isPreirreducible_of_not_countable hA).isPreconnected
    (isPreirreducible_of_not_countable hB).isPreconnected
    (nontrivial_of_not_countable hA) (nontrivial_of_not_countable hB)

/-- S000017 has P000065. -/
@[pibase_trait]
theorem cardinalityEqContinuum : CardinalityEqContinuum CocountableReal :=
  ⟨by rw [← Cardinal.mk_real]; exact Cardinal.mk_congr (WithTopology.equiv _ _)⟩

theorem finite_of_relCompact {R : Set CocountableReal}
    (hR : ∀ 𝒰 : Set (Set CocountableReal), IsOpenSetCover 𝒰 →
      ∃ 𝒱 ⊆ 𝒰, 𝒱.Finite ∧ R ⊆ ⋃₀ 𝒱) : R.Finite := by
  by_contra hinf
  have hinf : R.Infinite := hinf
  let f := hinf.natEmbedding
  let x : ℕ → CocountableReal := fun n ↦ f n
  have hx : Injective x := Subtype.val_injective.comp f.injective
  let U : ℕ → Set CocountableReal := fun n ↦ insert (x n) (range x)ᶜ
  have hmem : ∀ n m, x n ∈ U m ↔ n = m := fun n m ↦ by
    simp only [U, mem_insert_iff, mem_compl_iff, mem_range_self, not_true_eq_false, or_false]
    exact hx.eq_iff
  have hUo : ∀ n, IsOpen (U n) := fun n ↦ isOpen_of_countable_compl <|
    (countable_range x).mono fun z hz ↦ by_contra fun h ↦ hz (Or.inr h)
  have hcov : IsOpenSetCover (range U) := by
    refine ⟨forall_mem_range.2 hUo, eq_univ_of_forall fun z ↦ ?_⟩
    by_cases hz : z ∈ range x
    · obtain ⟨n, rfl⟩ := hz
      exact mem_sUnion.2 ⟨U n, mem_range_self _, (hmem n n).2 rfl⟩
    · exact mem_sUnion.2 ⟨U 0, mem_range_self _, Or.inr hz⟩
  obtain ⟨𝒱, h𝒱U, h𝒱f, hR𝒱⟩ := hR _ hcov
  have hU𝒱 : range U ⊆ 𝒱 := forall_mem_range.2 fun n ↦ by
    obtain ⟨V, hV, hxV⟩ := mem_sUnion.1 (hR𝒱 (f n).2)
    obtain ⟨m, rfl⟩ := h𝒱U hV
    rwa [(hmem n m).1 hxV]
  refine infinite_range_of_injective (f := U) (fun n m h ↦ ?_) (h𝒱f.subset hU𝒱)
  exact (hmem n m).1 (h ▸ (hmem n n).2 rfl)

/-- S000017 has P000071 false. -/
@[pibase_trait]
theorem not_sigmaRelativelyCompactSpace : ¬SigmaRelativelyCompactSpace CocountableReal := by
  rintro ⟨R, hR, hc⟩
  exact not_countable_univ (hR ▸ countable_iUnion fun n ↦ (finite_of_relCompact (hc n)).countable)

/-- S000017 has P000086. -/
@[pibase_trait]
theorem homogeneousSpace : HomogeneousSpace CocountableReal :=
  ⟨fun a b ↦ ⟨homeomorphOfEquiv (Equiv.swap a b), Equiv.swap_apply_left a b⟩⟩

/-- S000017 has P000089 false. -/
@[pibase_trait]
theorem not_fixedPointProperty : ¬FixedPointProperty CocountableReal := by
  rintro ⟨h⟩
  obtain ⟨x, hx⟩ := h ⟨fun x ↦ toC (ofC x + 1), continuous_of_injective' fun a b hab ↦ by
    have := congrArg (WithTopology.ofTopology) hab
    simpa using this⟩
  have := congrArg (WithTopology.ofTopology) hx
  simp at this

/-- S000017 has P000101 false. -/
@[pibase_trait]
theorem not_hasClosedRetracts : ¬HasClosedRetracts CocountableReal := by
  rintro ⟨h⟩
  set A : Set CocountableReal := ofC ⁻¹' Ici 0
  let neg : CocountableReal → CocountableReal := fun c ↦ toC (-ofC c)
  let g : CocountableReal → CocountableReal := fun x ↦ toC |ofC x|
  have hg : Continuous g := continuous_of_isClosed_preimage fun C hC ↦
    isClosed_of_countable <| (hC.union (hC.image neg)).mono fun z hz ↦ by
      rcases abs_choice (ofC z) with h | h
      · left
        have : g z = z := by simp only [g, h]
        exact this ▸ hz
      · right
        refine ⟨g z, hz, ?_⟩
        simp only [neg, g, h, neg_neg]
  let r : CocountableReal → A := fun x ↦ ⟨g x, abs_nonneg (ofC x)⟩
  have hA := h A ⟨r, continuous_induced_rng.2 hg, fun a ↦ Subtype.ext ?_⟩
  · rcases isClosed_iff'.1 hA with hA | hA
    · have : toC (-1) ∈ A := hA ▸ mem_univ _
      norm_num [A] at this
    · exact not_countable_preimage (not_countable_of_mk_eq (Cardinal.mk_Ici_real 0)) hA
  · change toC |ofC a.1| = a.1
    rw [abs_of_nonneg a.2]

/-- S000017 has P000126 false. -/
@[pibase_trait]
theorem not_doorSpace : ¬DoorSpace CocountableReal := by
  rintro ⟨h⟩
  have hA : ¬(ofC ⁻¹' Iio 0 : Set CocountableReal).Countable :=
    not_countable_preimage (not_countable_of_mk_eq (Cardinal.mk_Iio_real 0))
  have hB : ¬(ofC ⁻¹' Iio 0 : Set CocountableReal)ᶜ.Countable := by
    rw [← preimage_compl, compl_Iio]
    exact not_countable_preimage (not_countable_of_mk_eq (Cardinal.mk_Ici_real 0))
  rcases h (ofC ⁻¹' Iio 0) with ho | hc
  · exact hB (countable_compl_of_isOpen ho (x := toC (-1)) (by simp))
  · rcases isClosed_iff'.1 hc with hu | hc
    · have : toC 0 ∈ (ofC ⁻¹' Iio 0 : Set CocountableReal) := hu ▸ mem_univ _
      simp at this
    · exact hA hc

/-- S000017 has P000131. -/
@[pibase_trait]
theorem hereditarilyLindelofSpace : HereditarilyLindelofSpace CocountableReal := by
  refine ⟨fun s _ ↦ isLindelof_of_countable_subcover fun {ι} U hUo hsU ↦ ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨∅, countable_empty, empty_subset _⟩
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hsU hx)
  have hc := countable_compl_of_isOpen (hUo i₀) hi₀
  have : Nonempty ι := ⟨i₀⟩
  choose! j hj using fun y (hy : y ∈ s) ↦ mem_iUnion.1 (hsU hy)
  refine ⟨insert i₀ (j '' (s ∩ (U i₀)ᶜ)), ((hc.mono inter_subset_right).image j).insert i₀,
    fun y hy ↦ ?_⟩
  by_cases hyU : y ∈ U i₀
  · exact mem_biUnion (mem_insert _ _) hyU
  · exact mem_biUnion (mem_insert_of_mem _ (mem_image_of_mem j ⟨hy, hyU⟩)) (hj y hy)

/-- S000017 has P000151. -/
@[pibase_trait]
theorem strategicRothbergerSpace : StrategicRothbergerSpace CocountableReal := by
  classical
  let x₀ : CocountableReal := WithTopology.toTopology _ 0
  let U₀ : Set (Set CocountableReal) → Set CocountableReal := fun 𝒰 ↦
    if h : ∃ V ∈ 𝒰, x₀ ∈ V then h.choose else ∅
  let enum : Set CocountableReal → ℕ → CocountableReal := fun F ↦
    if h : F.Countable ∧ F.Nonempty then (h.1.exists_eq_range h.2).choose else fun _ ↦ x₀
  let cover : Set (Set CocountableReal) → CocountableReal → Set (Set CocountableReal) :=
    fun 𝒰 z ↦ if h : ∃ V ∈ 𝒰, z ∈ V then {h.choose} else ∅
  have hcover : ∀ 𝒰 z, cover 𝒰 z ⊆ 𝒰 ∧ (cover 𝒰 z).Subsingleton := fun 𝒰 z ↦ by
    simp only [cover]
    split_ifs with h
    · exact ⟨singleton_subset_iff.2 h.choose_spec.1, subsingleton_singleton⟩
    · exact ⟨empty_subset _, subsingleton_empty⟩
  have hex : ∀ 𝒰 : Set (Set CocountableReal), IsOpenSetCover 𝒰 → ∀ z, ∃ V ∈ 𝒰, z ∈ V :=
    fun 𝒰 h𝒰 z ↦ by simpa using (h𝒰.2.symm ▸ mem_univ z : z ∈ ⋃₀ 𝒰)
  have hcover' : ∀ 𝒰 : Set (Set CocountableReal), IsOpenSetCover 𝒰 → ∀ z,
      z ∈ ⋃₀ cover 𝒰 z := fun 𝒰 h𝒰 z ↦ by
    simp only [cover, dite_eq_left (hex 𝒰 h𝒰 z)]
    simpa using (hex 𝒰 h𝒰 z).choose_spec.2
  let pt : (n : ℕ) → (Fin (n + 1) → Set (Set CocountableReal)) → CocountableReal := fun n h ↦
    if n = 0 then x₀ else enum (U₀ (h 0))ᶜ (n - 1)
  refine ⟨fun n h ↦ cover (h (Fin.last n)) (pt n h), fun n h ↦ hcover _ _, fun 𝒰 h𝒰 ↦ ?_⟩
  have key : ∀ n, cover (𝒰 n) (pt n fun i ↦ 𝒰 i) =
      cover (𝒰 n) (if n = 0 then x₀ else enum (U₀ (𝒰 0))ᶜ (n - 1)) := fun n ↦ by
    simp [pt]
  simp only [Fin.val_last, key]
  refine ⟨fun U hU ↦ ?_, eq_univ_of_forall fun z ↦ ?_⟩
  · obtain ⟨S, ⟨n, rfl⟩, hUS⟩ := hU
    exact (h𝒰 n).1 U ((hcover _ _).1 hUS)
  · have h0 := hex _ (h𝒰 0) x₀
    have hU₀ : U₀ (𝒰 0) = h0.choose := dite_eq_left h0
    by_cases hz : z ∈ U₀ (𝒰 0)
    · refine mem_sUnion.2 ⟨h0.choose, mem_iUnion.2 ⟨0, ?_⟩, hU₀ ▸ hz⟩
      simp [cover, dite_eq_left h0]
    · have hopen : IsOpen (U₀ (𝒰 0)) := hU₀ ▸ (h𝒰 0).1 _ h0.choose_spec.1
      have hcnt : (U₀ (𝒰 0))ᶜ.Countable :=
        countable_compl_of_isOpen hopen (hU₀ ▸ h0.choose_spec.2 : x₀ ∈ U₀ (𝒰 0))
      have hc : (U₀ (𝒰 0))ᶜ.Countable ∧ (U₀ (𝒰 0))ᶜ.Nonempty := ⟨hcnt, z, hz⟩
      have he : (U₀ (𝒰 0))ᶜ = range (enum (U₀ (𝒰 0))ᶜ) := by
        simp only [enum, dite_eq_left hc]
        exact (hc.1.exists_eq_range hc.2).choose_spec
      obtain ⟨k, hk⟩ : z ∈ range (enum (U₀ (𝒰 0))ᶜ) := he ▸ hz
      have := hcover' _ (h𝒰 (k + 1)) z
      obtain ⟨V, hV, hzV⟩ := mem_sUnion.1 this
      refine mem_sUnion.2 ⟨V, mem_iUnion.2 ⟨k + 1, ?_⟩, hzV⟩
      simpa [← hk] using hV

/-- S000017 has P000168. -/
@[pibase_trait]
theorem countableSetsDiscrete : CountableSetsDiscrete CocountableReal := by
  refine ⟨fun S hS ↦ discreteTopology_subtype_iff'.2 fun y hy ↦
    ⟨(S \ {y})ᶜ, isOpen_of_countable_compl (by rw [compl_compl]; exact hS.mono sdiff_subset), ?_⟩⟩
  ext z
  by_cases hz : z = y <;> simp_all

/-- S000017 has P000172. -/
@[pibase_trait]
theorem radialSpace : RadialSpace CocountableReal := by
  refine ⟨fun A p hp ↦ ?_⟩
  by_cases hpA : p ∈ A
  · exact ⟨ℕ, inferInstance, inferInstance, inferInstance, inferInstance, fun _ ↦ p,
      fun _ ↦ hpA, tendsto_const_nhds⟩
  have hA : ¬A.Countable := fun hc ↦ hpA ((isClosed_of_countable hc).closure_eq ▸ hp)
  let ι := (Cardinal.aleph.{0} 1).ord.ToType
  have hι : #ι = Cardinal.aleph 1 := Cardinal.mk_ord_toType _
  have : NoMaxOrder ι := Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 1)
  have : Nonempty ι := by
    rw [← Cardinal.mk_ne_zero_iff, hι]; exact Cardinal.aleph_pos _ |>.ne'
  have hcof : Order.cof ι = Cardinal.aleph 1 := by
    rw [Ordinal.cof_toType]; exact Cardinal.isRegular_aleph_one.cof_ord
  have hle : #ι ≤ #A := by
    rw [hι]
    exact Cardinal.aleph_one_le_iff.2 (Cardinal.aleph0_lt_mk_iff.2 <|
      not_countable_iff.1 (by rwa [Set.countable_coe_iff]))
  obtain ⟨s⟩ := (Cardinal.le_def _ _).1 hle
  refine ⟨ι, inferInstance, inferInstance, ‹_›, ‹_›, fun i ↦ s i, fun i ↦ (s i).2, ?_⟩
  refine tendsto_nhds.2 fun V hVo hpV ↦ ?_
  have hS : ((fun i ↦ (s i : CocountableReal)) ⁻¹' Vᶜ).Countable :=
    (countable_compl_of_isOpen hVo hpV).preimage (Subtype.val_injective.comp s.injective)
  have hnc : ¬IsCofinal ((fun i ↦ (s i : CocountableReal)) ⁻¹' Vᶜ) := fun hc ↦ by
    have := (Order.cof_le hc).trans (Cardinal.le_aleph0_iff_set_countable.2 hS)
    rw [hcof] at this
    exact this.not_gt Cardinal.aleph0_lt_aleph_one
  simp only [IsCofinal, not_forall, not_exists, not_and] at hnc
  obtain ⟨a, ha⟩ := hnc
  exact eventually_atTop.2 ⟨a, fun i hi ↦ by_contra fun h ↦ ha i h hi⟩

/-- S000017 has P000189. -/
@[pibase_trait]
theorem sigmaConnectedSpace : SigmaConnectedSpace CocountableReal := by
  refine ⟨fun F hF hd hU ↦ ?_⟩
  by_cases h : ∃ n, F n = univ
  · obtain ⟨n, hn⟩ := h
    have key : ∀ k, (F k).Nonempty → k = n := fun k ⟨z, hz⟩ ↦ by
      by_contra hkn
      exact Set.disjoint_left.1 (hd hkn) hz (hn ▸ mem_univ z)
    exact fun i hi j hj ↦ (key i hi).trans (key j hj).symm
  · push Not at h
    exact absurd (hU ▸ countable_iUnion fun n ↦ (isClosed_iff'.1 (hF n)).resolve_left (h n))
      not_countable_univ

/-- S000017 has P000206. -/
@[pibase_trait]
theorem stronglyChoquetSpace : StronglyChoquetSpace CocountableReal := by
  refine ⟨⟨fun n h ↦ (h (Fin.last n)).2, fun n h ho hm ↦ ⟨ho, hm, subset_rfl⟩,
    fun m hm _ ↦ ?_⟩⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty, ← compl_univ_iff, compl_iInter] at hne
  exact not_countable_univ (hne ▸ countable_iUnion fun n ↦
    countable_compl_of_isOpen (hm n).1 (hm n).2)

/-- S000017 has P000219. -/
@[pibase_trait]
theorem torontoSpace : TorontoSpace CocountableReal := by
  refine ⟨fun Y hY ↦ ?_⟩
  obtain ⟨e⟩ := Cardinal.eq.1 hY
  exact ⟨{ e with
    continuous_toFun :=
      continuous_of_injective (fun _ ↦ isClosed_of_countable_subtype) e.injective
    continuous_invFun := continuous_induced_rng.2 <|
      continuous_of_injective' (Subtype.val_injective.comp e.symm.injective) }⟩

end PiBase.CocountableReal
