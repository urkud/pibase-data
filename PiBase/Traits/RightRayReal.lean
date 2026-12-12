module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.HereditarilyConnectedSpace
public import PiBase.Properties.MarkovRothbergerSpace
public import PiBase.Properties.FixedPointProperty
public import PiBase.Properties.HomogeneousSpace
public import PiBase.Properties.CardinalityEqContinuum
public import PiBase.Properties.MeagerSpace
public import PiBase.Properties.LocallyInjectivelyPathConnectedSpace
public import PiBase.Properties.InjectivelyPathConnectedSpace
public import PiBase.Spaces.RightRayReal

/-!
# Traits of `RightRayReal` (S000042)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.RightRayReal

/-- Open sets of the right ray topology on `ℝ`. -/
theorem isOpen_real_iff {s : Set ℝ} :
    IsOpen[generateFrom {S | ∃ y : ℝ, S = {x : ℝ | y < x}}] s ↔
      ∀ x ∈ s, ∃ y < x, Ioi y ⊆ s := by
  constructor
  · intro h
    induction h with
    | basic s hs =>
      obtain ⟨y, rfl⟩ := hs
      exact fun x hx ↦ ⟨y, hx, fun z hz ↦ hz⟩
    | univ => exact fun x _ ↦ ⟨x - 1, by linarith, subset_univ _⟩
    | inter s t _ _ ihs iht =>
      rintro x ⟨hxs, hxt⟩
      obtain ⟨a, ha, has⟩ := ihs x hxs
      obtain ⟨b, hb, hbt⟩ := iht x hxt
      exact ⟨max a b, max_lt ha hb, fun z hz ↦
        ⟨has (lt_of_le_of_lt (le_max_left _ _) hz), hbt (lt_of_le_of_lt (le_max_right _ _) hz)⟩⟩
    | sUnion F _ ih =>
      rintro x ⟨s, hs, hx⟩
      obtain ⟨y, hy, hys⟩ := ih s hs x hx
      exact ⟨y, hy, hys.trans (subset_sUnion_of_mem hs)⟩
  · intro h
    let : TopologicalSpace ℝ := generateFrom {S | ∃ y : ℝ, S = {x : ℝ | y < x}}
    refine isOpen_iff_forall_mem_open.2 fun x hx ↦ ?_
    obtain ⟨y, hy, hys⟩ := h x hx
    exact ⟨Ioi y, hys, GenerateOpen.basic _ ⟨y, rfl⟩, hy⟩

/-- Open sets of `RightRayReal`. -/
theorem isOpen_iff {s : Set RightRayReal} : IsOpen s ↔ ∀ x ∈ s, ∃ y < x, Ioi y ⊆ s := by
  rw [WithTopology.isOpen_iff, isOpen_real_iff]
  constructor
  · intro h x hx
    obtain ⟨y, hy, hys⟩ := h x.ofTopology hx
    exact ⟨WithTopology.toTopology _ y, hy, fun z hz ↦ hys hz⟩
  · intro h x hx
    obtain ⟨y, hy, hys⟩ := h _ hx
    exact ⟨y.ofTopology, hy, fun z hz ↦ hys hz⟩

/-- Open right rays are open. -/
theorem isOpen_Ioi (y : RightRayReal) : IsOpen (Ioi y) :=
  isOpen_iff.2 fun _ hx ↦ ⟨y, hx, subset_rfl⟩

/-- Open sets are upper sets. -/
theorem isUpperSet_of_isOpen {s : Set RightRayReal} (hs : IsOpen s) : IsUpperSet s := by
  intro x z hxz hx
  obtain ⟨y, hy, hys⟩ := isOpen_iff.1 hs x hx
  exact hys (lt_of_lt_of_le hy hxz)

/-- The identity map from the usual reals is continuous. -/
theorem continuous_toTopology :
    Continuous (WithTopology.toTopology _ : ℝ → RightRayReal) := by
  refine continuous_def.2 fun s hs ↦ isOpen_iff_forall_mem_open.2 fun x hx ↦ ?_
  obtain ⟨y, hy, hys⟩ := isOpen_iff.1 hs _ hx
  exact ⟨Ioi y.ofTopology, fun z hz ↦ hys hz, _root_.isOpen_Ioi, hy⟩

/-- Translation by `c`. -/
theorem continuous_shift (c : ℝ) :
    Continuous fun x : RightRayReal ↦
      (WithTopology.toTopology _ (x.ofTopology + c) : RightRayReal) := by
  refine continuous_def.2 fun s hs ↦ isOpen_iff.2 fun x hx ↦ ?_
  obtain ⟨y, hy, hys⟩ := isOpen_iff.1 hs _ hx
  refine ⟨WithTopology.toTopology _ (y.ofTopology - c), ?_, fun z hz ↦ hys ?_⟩
  · change y.ofTopology - c < x.ofTopology
    change y.ofTopology < x.ofTopology + c at hy
    linarith
  · change y.ofTopology - c < z.ofTopology at hz
    change y.ofTopology < z.ofTopology + c
    linarith

/-- Translation by `c` as a homeomorphism. -/
def shift (c : ℝ) : RightRayReal ≃ₜ RightRayReal where
  toFun x := WithTopology.toTopology _ (x.ofTopology + c)
  invFun x := WithTopology.toTopology _ (x.ofTopology + -c)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := continuous_shift c
  continuous_invFun := continuous_shift (-c)

/-- Order-connected subsets are injectively path connected. -/
theorem injectivelyPathConnectedSpace_of_ordConnected (U : Set RightRayReal)
    (hU : U.OrdConnected) : InjectivelyPathConnectedSpace U := by
  refine ⟨fun a b hab ↦ ?_⟩
  set p := a.1.ofTopology
  set q := b.1.ofTopology
  have hpq : q - p ≠ 0 := by
    intro h
    apply hab
    apply Subtype.ext
    apply WithTopology.ofTopology_injective
    change p = q
    linarith
  have hmem (t : unitInterval) : WithTopology.toTopology _ (p + t * (q - p)) ∈ U := by
    apply hU.uIcc_subset a.2 b.2
    rw [mem_uIcc]
    change p ≤ _ ∧ _ ≤ q ∨ q ≤ _ ∧ _ ≤ p
    have h0 := t.2.1
    have h1 := t.2.2
    rcases le_total p q with h | h
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith
  let γ : C(unitInterval, U) := ⟨fun t ↦ ⟨_, hmem t⟩,
    (continuous_toTopology.comp (by fun_prop)).subtype_mk _⟩
  refine ⟨⟨γ, ?_, ?_⟩, fun s t hst ↦ ?_⟩
  · apply Subtype.ext; simp [γ, p]
  · apply Subtype.ext; simp [γ, p, q]
  · have := congrArg (fun x : U ↦ x.1.ofTopology) hst
    change p + s * (q - p) = p + t * (q - p) at this
    exact Subtype.ext (mul_right_cancel₀ hpq (by linarith))

/-- S000042 has P000001. -/
@[pibase_trait]
theorem t0Space : T0Space RightRayReal := by
  refine t0Space_iff_inseparable _ |>.2 fun x y h ↦ ?_
  rw [inseparable_iff_forall_isOpen] at h
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · exact absurd ((h _ (isOpen_Ioi x)).2 hxy) (lt_irrefl x)
  · rfl
  · exact absurd ((h _ (isOpen_Ioi y)).1 hxy) (lt_irrefl y)

/-- S000042 has P000027. -/
@[pibase_trait]
theorem secondCountableTopology : SecondCountableTopology RightRayReal := by
  have h : generateFrom {S | ∃ y : ℝ, S = {x : ℝ | y < x}} =
      generateFrom (range fun q : ℚ ↦ Ioi (q : ℝ)) := by
    refine le_antisymm (generateFrom_anti ?_) (le_generateFrom ?_)
    · rintro _ ⟨q, rfl⟩
      exact ⟨q, rfl⟩
    · rintro _ ⟨y, rfl⟩
      have : {x : ℝ | y < x} = ⋃ q : ℚ, ⋃ (_ : y < q), Ioi (q : ℝ) := by
        ext x
        simp only [mem_ofPred_eq, mem_iUnion, mem_Ioi, exists_prop]
        constructor
        · intro hx
          obtain ⟨q, hq⟩ := exists_rat_btwn hx
          exact ⟨q, hq⟩
        · rintro ⟨q, hq, hqx⟩
          exact hq.trans hqx
      rw [this]
      exact @isOpen_iUnion _ _ (generateFrom _) _ fun q ↦ @isOpen_iUnion _ _ (generateFrom _) _
        fun _ ↦ GenerateOpen.basic _ ⟨q, rfl⟩
  have hs : @SecondCountableTopology ℝ (generateFrom {S | ∃ y : ℝ, S = {x : ℝ | y < x}}) :=
    @SecondCountableTopology.mk ℝ (generateFrom _) ⟨_, countable_range fun q : ℚ ↦ Ioi (q : ℝ), h⟩
  have := @secondCountableTopology_induced RightRayReal ℝ (generateFrom _) hs
    WithTopology.ofTopology
  rwa [← WithTopology.topology_eq_induced] at this

/-- S000042 has P000038. -/
@[pibase_trait]
theorem injectivelyPathConnectedSpace : InjectivelyPathConnectedSpace RightRayReal := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨γ, hγ⟩ :=
    (injectivelyPathConnectedSpace_of_ordConnected univ ordConnected_univ).exists_path
      ⟨x, trivial⟩ ⟨y, trivial⟩ fun h ↦ hxy (congrArg Subtype.val h)
  exact ⟨γ.map continuous_subtypeVal, Subtype.val_injective.comp hγ⟩

/-- S000042 has P000043. -/
@[pibase_trait]
theorem locallyInjectivelyPathConnectedSpace :
    LocallyInjectivelyPathConnectedSpace RightRayReal := by
  have : {U : Set RightRayReal | IsOpen U ∧ InjectivelyPathConnectedSpace U} =
      {U | IsOpen U} := by
    ext U
    exact ⟨And.left, fun h ↦
      ⟨h, injectivelyPathConnectedSpace_of_ordConnected U (isUpperSet_of_isOpen h).ordConnected⟩⟩
  exact ⟨this ▸ isTopologicalBasis_opens⟩

/-- S000042 has P000056. -/
@[pibase_trait]
theorem meagerSpace : MeagerSpace RightRayReal := by
  have hnd (a : RightRayReal) : IsNowhereDense (Iic a) := by
    have hc : IsClosed (Iic a) := by
      rw [← isOpen_compl_iff, compl_Iic]
      exact isOpen_Ioi a
    rw [hc.isNowhereDense_iff, eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨b, hb⟩ := exists_gt a
    have := isUpperSet_of_isOpen isOpen_interior (le_max_left x b) hx
    exact absurd (interior_subset this : max x b ≤ a) (not_le.2 (hb.trans_le (le_max_right _ _)))
  have : (univ : Set RightRayReal) = ⋃ n : ℕ, Iic (WithTopology.toTopology _ (n : ℝ)) := by
    refine (eq_univ_of_forall fun x ↦ ?_).symm
    obtain ⟨n, hn⟩ := exists_nat_ge x.ofTopology
    exact mem_iUnion.2 ⟨n, hn⟩
  exact ⟨this ▸ isMeagre_iUnion fun n ↦ (hnd _).isMeagre⟩

/-- S000042 has P000065. -/
@[pibase_trait]
theorem cardinalityEqContinuum : CardinalityEqContinuum RightRayReal :=
  ⟨(Cardinal.mk_congr (WithTopology.equiv ℝ _)).trans Cardinal.mk_real⟩

/-- S000042 has P000086. -/
@[pibase_trait]
theorem homogeneousSpace : HomogeneousSpace RightRayReal := by
  refine ⟨fun a b ↦ ⟨shift (b.ofTopology - a.ofTopology), ?_⟩⟩
  apply WithTopology.ofTopology_injective
  change a.ofTopology + (b.ofTopology - a.ofTopology) = b.ofTopology
  ring

/-- S000042 has P000089 false. -/
@[pibase_trait]
theorem not_fixedPointProperty : ¬FixedPointProperty RightRayReal := by
  rintro ⟨h⟩
  obtain ⟨x, hx⟩ := h ⟨shift 1, (shift 1).continuous⟩
  have := congrArg WithTopology.ofTopology hx
  change x.ofTopology + 1 = x.ofTopology at this
  linarith

/-- S000042 has P000130. -/
@[pibase_trait]
theorem locallyCompactSpace : LocallyCompactSpace RightRayReal := by
  refine ⟨fun x n hn ↦ ?_⟩
  obtain ⟨U, hUn, hU, hxU⟩ := mem_nhds_iff.1 hn
  obtain ⟨y, hy, hyU⟩ := isOpen_iff.1 hU x hxU
  obtain ⟨z, hyz, hzx⟩ := exists_between hy
  refine ⟨Ici z, mem_nhds_iff.2 ⟨Ioi z, Ioi_subset_Ici_self, isOpen_Ioi z, hzx⟩,
    fun w hw ↦ hUn (hyU (hyz.trans_le hw)), ?_⟩
  refine isCompact_of_finite_subcover fun V hV hcover ↦ ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover ((mem_Ici.2 le_rfl : z ∈ Ici z)))
  exact ⟨{i}, fun w hw ↦ by simpa using isUpperSet_of_isOpen (hV i) hw hi⟩

/-- S000042 has P000152. -/
@[pibase_trait]
theorem markovRothbergerSpace : MarkovRothbergerSpace RightRayReal := by
  classical
  let f : ℕ → RightRayReal := fun n ↦ WithTopology.toTopology _ (-(n : ℝ))
  let σ : ℕ → Set (Set RightRayReal) → Set (Set RightRayReal) := fun n 𝒰 ↦
    if h : ∃ U ∈ 𝒰, f n ∈ U then {h.choose} else ∅
  refine ⟨⟨σ, fun n 𝒰 ↦ ?_, fun 𝒰 h𝒰 ↦ ⟨?_, ?_⟩⟩⟩
  · simp only [σ]
    split_ifs with h
    · exact ⟨singleton_subset_iff.2 h.choose_spec.1, subsingleton_singleton⟩
    · exact ⟨empty_subset _, subsingleton_empty⟩
  · intro U hU
    obtain ⟨n, hn⟩ := mem_iUnion.1 hU
    simp only [σ] at hn
    split_ifs at hn with h
    · rw [mem_singleton_iff.1 hn]; exact (h𝒰 n).1 _ h.choose_spec.1
    · exact absurd hn (notMem_empty _)
  · refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (-x.ofTopology)
    have h : ∃ U ∈ 𝒰 n, f n ∈ U := by
      have := (h𝒰 n).2 ▸ mem_univ (f n)
      simpa using this
    have hle : f n ≤ x := by
      change -(n : ℝ) ≤ x.ofTopology
      linarith
    refine ⟨h.choose, mem_iUnion.2 ⟨n, ?_⟩,
      isUpperSet_of_isOpen ((h𝒰 n).1 _ h.choose_spec.1) hle h.choose_spec.2⟩
    simp only [σ, dite_eq_left h, mem_singleton_iff]

/-- S000042 has P000196. -/
@[pibase_trait]
theorem hereditarilyConnectedSpace : HereditarilyConnectedSpace RightRayReal := by
  refine ⟨fun S ↦ IsPreirreducible.isPreconnected fun u v hu hv ⟨x, hxS, hxu⟩ ⟨y, hyS, hyv⟩ ↦ ?_⟩
  rcases le_total x y with hxy | hxy
  · exact ⟨y, hyS, isUpperSet_of_isOpen hu hxy hxu, hyv⟩
  · exact ⟨x, hxS, hxu, isUpperSet_of_isOpen hv hxy hyv⟩

end PiBase.RightRayReal
