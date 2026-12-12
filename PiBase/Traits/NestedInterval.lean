module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.ArtinianSpace
public import PiBase.Properties.HereditarilyConnectedSpace
public import PiBase.Properties.HasIsolatedPoint
public import PiBase.Properties.CardinalityEqContinuum
public import PiBase.Properties.LocallyInjectivelyPathConnectedSpace
public import PiBase.Properties.InjectivelyPathConnectedSpace
public import PiBase.Properties.CountablyMetacompactSpace
public import PiBase.Spaces.NestedInterval

/-!
# Traits of `NestedInterval` (S000044)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.NestedInterval

/-- `n ↦ n / (n + 1)` is monotone. -/
theorem monotone_frac : Monotone fun n : ℕ ↦ (n : ℝ) / (n + 1) := by
  intro a b h
  have h' : (a : ℝ) ≤ b := by exact_mod_cast h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- `n / (n + 1) < 1`. -/
theorem frac_lt_one (n : ℕ) : (n : ℝ) / (n + 1) < 1 :=
  (div_lt_one (by positivity)).2 (by linarith)

/-- `n / (n + 1)` eventually exceeds any `x < 1`. -/
theorem exists_lt_frac {x : ℝ} (hx : x < 1) : ∃ n : ℕ, x < (n : ℝ) / (n + 1) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
  refine ⟨n, ?_⟩
  have : (n : ℝ) / (n + 1) = 1 - 1 / (n + 1) := by field_simp; ring
  rw [this]
  linarith

/-- Open sets of the nested interval topology on `(0, 1)`. -/
theorem isOpen_carrier_iff {s : Set Carrier} :
    IsOpen[generateFrom
      {S | ∃ n : ℕ, 1 ≤ n ∧ S = {x : NestedInterval.Carrier | x.val < (n : ℝ) / (n + 1)}}] s ↔
      s = univ ∨ ∃ n : ℕ, s = {x : Carrier | x.val < (n : ℝ) / (n + 1)} := by
  constructor
  · intro h
    induction h with
    | basic s hs =>
      obtain ⟨n, _, rfl⟩ := hs
      exact .inr ⟨n, rfl⟩
    | univ => exact .inl rfl
    | inter s t _ _ ihs iht =>
      rcases ihs with rfl | ⟨n, rfl⟩ <;> rcases iht with rfl | ⟨m, rfl⟩
      · exact .inl (univ_inter _)
      · exact .inr ⟨m, univ_inter _⟩
      · exact .inr ⟨n, inter_univ _⟩
      · refine .inr ⟨min n m, ?_⟩
        have hmin : ((min n m : ℕ) : ℝ) / ((min n m : ℕ) + 1) =
            min ((n : ℝ) / (n + 1)) ((m : ℝ) / (m + 1)) := monotone_frac.map_min
        ext x
        simp only [mem_inter_iff, mem_ofPred_eq]
        rw [hmin, lt_min_iff]
    | sUnion F _ ih =>
      by_cases hu : univ ∈ F
      · exact .inl (eq_univ_of_univ_subset (subset_sUnion_of_mem hu))
      have hF : ∀ s ∈ F, ∃ n : ℕ, s = {x : Carrier | x.val < (n : ℝ) / (n + 1)} :=
        fun s hs ↦ (ih s hs).resolve_left fun h ↦ hu (h ▸ hs)
      set N := {n : ℕ | {x : Carrier | x.val < (n : ℝ) / (n + 1)} ∈ F}
      by_cases hb : BddAbove N
      · refine .inr ⟨sSup N, ?_⟩
        ext x
        constructor
        · rintro ⟨s, hs, hx⟩
          obtain ⟨n, rfl⟩ := hF s hs
          exact lt_of_lt_of_le hx (monotone_frac (le_csSup hb hs))
        · intro hx
          rcases N.eq_empty_or_nonempty with hN | hN
          · rw [hN, sSup_empty, Nat.bot_eq_zero] at hx
            simp only [mem_ofPred_eq, CharP.cast_eq_zero, zero_add, div_one] at hx
            exact absurd x.2.1 (not_lt.2 hx.le)
          · exact ⟨_, Nat.sSup_mem hN hb, hx⟩
      · refine .inl (eq_univ_of_forall fun x ↦ ?_)
        obtain ⟨m, hm⟩ := exists_lt_frac x.2.2
        rw [not_bddAbove_iff] at hb
        obtain ⟨n, hn, hmn⟩ := hb m
        exact ⟨_, hn, hm.trans_le (monotone_frac hmn.le)⟩
  · let : TopologicalSpace Carrier := generateFrom
      {S | ∃ n : ℕ, 1 ≤ n ∧ S = {x : NestedInterval.Carrier | x.val < (n : ℝ) / (n + 1)}}
    rintro (rfl | ⟨n, rfl⟩)
    · exact isOpen_univ
    · rcases n with _ | n
      · convert isOpen_empty using 1
        ext x
        simpa using x.2.1.le
      · exact GenerateOpen.basic _ ⟨n + 1, by omega, rfl⟩

/-- The basic open sets `{x | x < n / (n + 1)}`. -/
def U (n : ℕ) : Set NestedInterval := {x | x.ofTopology.val < (n : ℝ) / (n + 1)}

/-- Open sets of `NestedInterval`. -/
theorem isOpen_iff {s : Set NestedInterval} : IsOpen s ↔ s = univ ∨ ∃ n, s = U n := by
  rw [WithTopology.isOpen_iff, isOpen_carrier_iff]
  have hi := (WithTopology.toTopology_surjective (X := Carrier) (generateFrom
    {S | ∃ n : ℕ, 1 ≤ n ∧ S = {x : NestedInterval.Carrier | x.val < (n : ℝ) / (n + 1)}}))
    |>.preimage_injective
  exact or_congr ⟨fun h ↦ hi h, fun h ↦ h ▸ rfl⟩
    (exists_congr fun n ↦ ⟨fun h ↦ hi h, fun h ↦ h ▸ rfl⟩)

/-- The sets `U n` are open. -/
theorem isOpen_U (n : ℕ) : IsOpen (U n) := isOpen_iff.2 (.inr ⟨n, rfl⟩)

/-- `U` is monotone. -/
theorem monotone_U : Monotone U := fun _ _ h _ hx ↦ lt_of_lt_of_le hx (monotone_frac h)

/-- `U 0` is empty. -/
theorem U_zero : U 0 = ∅ := by
  ext x
  simpa [U] using x.ofTopology.2.1.le

/-- Open sets are lower sets. -/
theorem isLowerSet_of_isOpen {s : Set NestedInterval} (hs : IsOpen s) : IsLowerSet s := by
  rcases isOpen_iff.1 hs with rfl | ⟨n, rfl⟩
  · exact isLowerSet_univ
  · exact fun x y hyx hx ↦ show y.ofTopology.val < _ from lt_of_le_of_lt hyx hx

/-- Every nonempty open set contains `U 1`. -/
theorem U_one_subset {s : Set NestedInterval} (hs : IsOpen s) (hne : s.Nonempty) : U 1 ⊆ s := by
  rcases isOpen_iff.1 hs with rfl | ⟨n, rfl⟩
  · exact subset_univ _
  · rcases n with _ | n
    · rw [U_zero] at hne
      exact absurd hne not_nonempty_empty
    · exact monotone_U (by omega)

/-- The point of `NestedInterval` with value `r`. -/
def pt (r : ℝ) (h : 0 < r ∧ r < 1) : NestedInterval := WithTopology.toTopology _ ⟨r, h⟩

/-- Points below `1 / 2` lie in `U 1`. -/
theorem pt_mem_U_one {r : ℝ} (h : 0 < r ∧ r < 1) (hr : r < 1 / 2) : pt r h ∈ U 1 := by
  change r < ((1 : ℕ) : ℝ) / ((1 : ℕ) + 1)
  norm_num
  linarith

/-- The identity map from the usual `(0, 1)` is continuous. -/
theorem continuous_toTopology :
    Continuous (WithTopology.toTopology _ : Carrier → NestedInterval) := by
  refine continuous_def.2 fun s hs ↦ ?_
  rcases isOpen_iff.1 hs with rfl | ⟨n, rfl⟩
  · exact isOpen_univ
  · exact isOpen_lt continuous_subtypeVal continuous_const

/-- Order-connected subsets are injectively path connected. -/
theorem injectivelyPathConnectedSpace_of_ordConnected (V : Set NestedInterval)
    (hV : V.OrdConnected) : InjectivelyPathConnectedSpace V := by
  refine ⟨fun a b hab ↦ ?_⟩
  set p := a.1.ofTopology.val
  set q := b.1.ofTopology.val
  have hp := a.1.ofTopology.2
  have hq := b.1.ofTopology.2
  have hpq : q - p ≠ 0 := by
    intro h
    apply hab
    apply Subtype.ext
    apply WithTopology.ofTopology_injective
    apply Subtype.ext
    change p = q
    linarith
  have h01 (t : unitInterval) : 0 < p + t * (q - p) ∧ p + t * (q - p) < 1 := by
    have h0 := t.2.1
    have h1 := t.2.2
    constructor <;> nlinarith [mul_nonneg h0 hq.1.le, mul_nonneg (sub_nonneg.2 h1) hp.1.le,
      mul_nonneg h0 (sub_nonneg.2 hq.2.le), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hp.2.le)]
  have hmem (t : unitInterval) : pt _ (h01 t) ∈ V := by
    apply hV.uIcc_subset a.2 b.2
    rw [mem_uIcc]
    change p ≤ p + t * (q - p) ∧ p + t * (q - p) ≤ q ∨
      q ≤ p + t * (q - p) ∧ p + t * (q - p) ≤ p
    have h0 := t.2.1
    have h1 := t.2.2
    rcases le_total p q with h | h
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith
  let γ : C(unitInterval, V) := ⟨fun t ↦ ⟨_, hmem t⟩,
    (continuous_toTopology.comp ((by fun_prop : Continuous fun t : unitInterval ↦
      p + t * (q - p)).subtype_mk _)).subtype_mk _⟩
  refine ⟨⟨γ, ?_, ?_⟩, fun s t hst ↦ ?_⟩
  · apply Subtype.ext; apply WithTopology.ofTopology_injective; apply Subtype.ext
    change p + ((0 : unitInterval) : ℝ) * (q - p) = p
    simp
  · apply Subtype.ext; apply WithTopology.ofTopology_injective; apply Subtype.ext
    change p + ((1 : unitInterval) : ℝ) * (q - p) = q
    simp
  · have := congrArg (fun x : V ↦ x.1.ofTopology.val) hst
    change p + s * (q - p) = p + t * (q - p) at this
    exact Subtype.ext (mul_right_cancel₀ hpq (by linarith))

/-- S000044 has P000027. -/
@[pibase_trait]
theorem secondCountableTopology : SecondCountableTopology NestedInterval := by
  have hs : @SecondCountableTopology Carrier (generateFrom
      {S | ∃ n : ℕ, 1 ≤ n ∧ S = {x : NestedInterval.Carrier | x.val < (n : ℝ) / (n + 1)}}) :=
    @SecondCountableTopology.mk Carrier (generateFrom _) ⟨_, (countable_range fun n : ℕ ↦
      {x : NestedInterval.Carrier | x.val < (n : ℝ) / (n + 1)}).mono
      (by rintro _ ⟨n, _, rfl⟩; exact ⟨n, rfl⟩), rfl⟩
  have := @secondCountableTopology_induced NestedInterval Carrier (generateFrom _) hs
    WithTopology.ofTopology
  rwa [← WithTopology.topology_eq_induced] at this

/-- S000044 has P000033 false. -/
@[pibase_trait]
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace NestedInterval := by
  rintro ⟨h⟩
  have hcover : ⋃₀ range U = univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨m, hm⟩ := exists_lt_frac x.ofTopology.2.2
    exact ⟨U m, ⟨m, rfl⟩, hm⟩
  obtain ⟨𝒱, ⟨hVo, hVc⟩, hVr, hVf⟩ :=
    h (range U) ⟨by rintro _ ⟨n, rfl⟩; exact isOpen_U n, hcover⟩ (countable_range U)
  have h4 : (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 := by norm_num
  have hfin : 𝒱.Finite := ((hVf (pt _ h4)).insert ∅).subset fun V hV ↦ by
    by_cases he : V = ∅
    · exact .inl he
    · exact .inr ⟨hV, U_one_subset (hVo V hV) (ne_empty_iff_nonempty.1 he)
        (pt_mem_U_one h4 (by norm_num))⟩
  have : ∀ V : 𝒱, ∃ n, (V : Set NestedInterval) ⊆ U n := fun V ↦ by
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hVr V V.2
    exact ⟨n, hn⟩
  choose g hg using this
  have := hfin.to_subtype
  obtain ⟨M, hM⟩ := Finite.exists_le g
  have hc := frac_lt_one M
  have hc0 : (0 : ℝ) ≤ (M : ℝ) / (M + 1) := by positivity
  have hr : 0 < (1 + (M : ℝ) / (M + 1)) / 2 ∧ (1 + (M : ℝ) / (M + 1)) / 2 < 1 := by
    constructor <;> linarith
  obtain ⟨V, hV, hx⟩ := hVc ▸ mem_univ (pt _ hr)
  have : pt _ hr ∈ U M := monotone_U (hM ⟨V, hV⟩) (hg ⟨V, hV⟩ hx)
  change (1 + (M : ℝ) / (M + 1)) / 2 < (M : ℝ) / (M + 1) at this
  linarith

/-- S000044 has P000038. -/
@[pibase_trait]
theorem injectivelyPathConnectedSpace : InjectivelyPathConnectedSpace NestedInterval := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨γ, hγ⟩ :=
    (injectivelyPathConnectedSpace_of_ordConnected univ ordConnected_univ).exists_path
      ⟨x, trivial⟩ ⟨y, trivial⟩ fun h ↦ hxy (congrArg Subtype.val h)
  exact ⟨γ.map continuous_subtypeVal, Subtype.val_injective.comp hγ⟩

/-- S000044 has P000043. -/
@[pibase_trait]
theorem locallyInjectivelyPathConnectedSpace :
    LocallyInjectivelyPathConnectedSpace NestedInterval := by
  have : {V : Set NestedInterval | IsOpen V ∧ InjectivelyPathConnectedSpace V} =
      {V | IsOpen V} := by
    ext V
    exact ⟨And.left, fun h ↦
      ⟨h, injectivelyPathConnectedSpace_of_ordConnected V (isLowerSet_of_isOpen h).ordConnected⟩⟩
  exact ⟨this ▸ isTopologicalBasis_opens⟩

/-- S000044 has P000065. -/
@[pibase_trait]
theorem cardinalityEqContinuum : CardinalityEqContinuum NestedInterval :=
  ⟨(Cardinal.mk_congr (WithTopology.equiv Carrier _)).trans (Cardinal.mk_Ioo_real zero_lt_one)⟩

/-- S000044 has P000139 false. -/
@[pibase_trait]
theorem not_hasIsolatedPoint : ¬HasIsolatedPoint NestedInterval := by
  rintro ⟨x, hx⟩
  have h4 : (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 := by norm_num
  have h3 : (0 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) < 1 := by norm_num
  have hs := U_one_subset hx (singleton_nonempty x)
  have e4 := hs (pt_mem_U_one h4 (by norm_num))
  have e3 := hs (pt_mem_U_one h3 (by norm_num))
  rw [mem_singleton_iff] at e4 e3
  have := congrArg (fun y : NestedInterval ↦ y.ofTopology.val) (e4.trans e3.symm)
  change (1 / 4 : ℝ) = 1 / 3 at this
  norm_num at this

/-- S000044 has P000196. -/
@[pibase_trait]
theorem hereditarilyConnectedSpace : HereditarilyConnectedSpace NestedInterval := by
  refine ⟨fun S ↦ IsPreirreducible.isPreconnected fun u v hu hv ⟨x, hxS, hxu⟩ ⟨y, hyS, hyv⟩ ↦ ?_⟩
  rcases le_total x y with hxy | hxy
  · exact ⟨x, hxS, hxu, isLowerSet_of_isOpen hv hxy hyv⟩
  · exact ⟨y, hyS, isLowerSet_of_isOpen hu hxy hxu, hyv⟩

/-- S000044 has P000226. -/
@[pibase_trait]
theorem artinianSpace : ArtinianSpace NestedInterval := by
  have key (n : ℕ) : Acc (· < ·) (⟨U n, isOpen_U n⟩ : Opens NestedInterval) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      refine Acc.intro _ fun V hV ↦ ?_
      rcases isOpen_iff.1 V.2 with h | ⟨k, hk⟩
      · exact absurd (fun x _ ↦ show x ∈ V.carrier by rw [h]; trivial) hV.not_ge
      · obtain rfl : V = ⟨U k, isOpen_U k⟩ := Opens.ext hk
        refine ih k (lt_of_not_ge fun hnk ↦ hV.not_ge ?_)
        exact monotone_U hnk
  refine ⟨⟨fun V ↦ ?_⟩⟩
  rcases isOpen_iff.1 V.2 with h | ⟨k, hk⟩
  · refine Acc.intro _ fun W hW ↦ ?_
    rcases isOpen_iff.1 W.2 with h' | ⟨m, hm⟩
    · exact absurd (fun x _ ↦ show x ∈ W.carrier by rw [h']; trivial) hW.not_ge
    · obtain rfl : W = ⟨U m, isOpen_U m⟩ := Opens.ext hm
      exact key m
  · obtain rfl : V = ⟨U k, isOpen_U k⟩ := Opens.ext hk
    exact key k

end PiBase.NestedInterval
