module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.CutPointSpace
public import PiBase.Properties.CountablyInfinite
public import PiBase.Properties.StronglyParacompactSpace
public import PiBase.Properties.LocallyFiniteSpace
public import PiBase.Properties.FixedPointProperty
public import PiBase.Properties.LocallyRelativelyCompactSpace
public import PiBase.Properties.WeaklyCountablyCompactSpace
public import PiBase.Properties.SemiregularSpace
public import PiBase.Spaces.KhalimskyLine

/-!
# Traits of `KhalimskyLine` (S000051)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.KhalimskyLine

/-- The point of the Khalimsky line corresponding to an integer. -/
def mk (n : ℤ) : KhalimskyLine := WithTopology.toTopology _ n

/-- The integer corresponding to a point of the Khalimsky line. -/
def v (x : KhalimskyLine) : ℤ := WithTopology.ofTopology x

@[simp] theorem v_mk (n : ℤ) : v (mk n) = n := rfl

@[simp] theorem mk_v (x : KhalimskyLine) : mk (v x) = x := rfl

theorem v_injective : Function.Injective v := WithTopology.ofTopology_injective _

/-- The smallest neighborhood of `y`, as a set of integers. -/
def nb (y : ℤ) : Set ℤ := {x | x = y ∨ (y % 2 = 0 ∧ (x = y - 1 ∨ x = y + 1))}

/-- The topology on `ℤ` defining the Khalimsky line. -/
abbrev tK : TopologicalSpace ℤ :=
  generateFrom
    ({S | ∃ i : ℤ, S = {x : ℤ | x = 2 * i - 1 ∨ x = 2 * i ∨ x = 2 * i + 1}} ∪
      {S | ∃ i : ℤ, S = {x : ℤ | x = 2 * i + 1}})

theorem isOpen_tK_iff {S : Set ℤ} :
    IsOpen[tK] S ↔ ∀ y ∈ S, y % 2 = 0 → y - 1 ∈ S ∧ y + 1 ∈ S := by
  constructor
  · intro h
    induction h with
    | basic S hS =>
      rcases hS with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> intro y hy hy2 <;>
        simp only [Set.mem_ofPred_eq] at * <;> omega
    | univ => simp
    | inter S T _ _ hS hT => exact fun y hy h2 ↦ ⟨⟨(hS y hy.1 h2).1, (hT y hy.2 h2).1⟩,
        ⟨(hS y hy.1 h2).2, (hT y hy.2 h2).2⟩⟩
    | sUnion F _ hF =>
      rintro y ⟨S, hSF, hyS⟩ h2
      exact ⟨⟨S, hSF, (hF S hSF y hyS h2).1⟩, ⟨S, hSF, (hF S hSF y hyS h2).2⟩⟩
  · intro h
    have : S = ⋃ y ∈ S, nb y := by
      ext x
      simp only [mem_iUnion, nb, Set.mem_ofPred_eq, exists_prop]
      constructor
      · exact fun hx ↦ ⟨x, hx, Or.inl rfl⟩
      · rintro ⟨y, hy, rfl | ⟨h2, rfl | rfl⟩⟩
        exacts [hy, (h y hy h2).1, (h y hy h2).2]
    rw [this]
    refine @isOpen_biUnion ℤ ℤ tK _ _ fun y _ ↦ isOpen_generateFrom_of_mem ?_
    rcases Int.emod_two_eq_zero_or_one y with h2 | h2
    · refine Or.inl ⟨y / 2, ?_⟩
      ext x; simp only [nb, Set.mem_ofPred_eq]; omega
    · refine Or.inr ⟨y / 2, ?_⟩
      ext x; simp only [nb, Set.mem_ofPred_eq]; omega

theorem isOpen_iff {s : Set KhalimskyLine} :
    IsOpen s ↔ ∀ y : ℤ, mk y ∈ s → y % 2 = 0 → mk (y - 1) ∈ s ∧ mk (y + 1) ∈ s :=
  (WithTopology.isOpen_iff _).trans isOpen_tK_iff

/-- The smallest open neighborhood of a point. -/
def nbK (y : ℤ) : Set KhalimskyLine := v ⁻¹' nb y

theorem isOpen_nbK (y : ℤ) : IsOpen (nbK y) :=
  isOpen_iff.2 fun z hz _ ↦ by
    simp only [nbK, nb, mem_preimage, Set.mem_ofPred_eq, v_mk] at hz ⊢; omega

theorem mem_nbK_self (y : ℤ) : mk y ∈ nbK y := Or.inl rfl

theorem specializes_iff {x y : ℤ} : mk x ⤳ mk y ↔ x ∈ nb y := by
  constructor
  · intro h
    exact specializes_iff_forall_open.1 h _ (isOpen_nbK y) (mem_nbK_self y)
  · intro hx
    refine specializes_iff_forall_open.2 fun s hs hy ↦ ?_
    rcases hx with rfl | ⟨h2, rfl | rfl⟩
    exacts [hy, (isOpen_iff.1 hs y hy h2).1, (isOpen_iff.1 hs y hy h2).2]

theorem nhds_eq (y : ℤ) : 𝓝 (mk y) = 𝓟 (nbK y) := by
  refine le_antisymm (le_principal_iff.2 ((isOpen_nbK y).mem_nhds (mem_nbK_self y))) ?_
  intro s hs z hz
  exact mem_of_mem_nhds ((specializes_iff.2 hz) hs)

theorem mem_nbK {x : KhalimskyLine} {y : ℤ} : x ∈ nbK y ↔ v x ∈ nb y := Iff.rfl

theorem mem_closure_iff {A : Set KhalimskyLine} {z : ℤ} :
    mk z ∈ closure A ↔ ∃ a : ℤ, mk a ∈ A ∧ a ∈ nb z := by
  rw [mem_closure_iff_nhds, nhds_eq]
  simp only [mem_principal]
  constructor
  · intro h
    obtain ⟨x, hx, hxA⟩ := h _ subset_rfl
    exact ⟨v x, hxA, hx⟩
  · rintro ⟨a, ha, hnb⟩ t ht
    exact ⟨mk a, ht hnb, ha⟩

theorem mem_interior_iff {A : Set KhalimskyLine} {z : ℤ} :
    mk z ∈ interior A ↔ ∀ a ∈ nb z, mk a ∈ A := by
  rw [mem_interior_iff_mem_nhds, nhds_eq, mem_principal]
  exact ⟨fun h a ha ↦ h ha, fun h x hx ↦ h _ hx⟩

theorem finite_nbK (y : ℤ) : (nbK y).Finite :=
  ((finite_Icc (y - 1) (y + 1)).preimage v_injective.injOn).subset
    fun x hx ↦ by
      simp only [mem_nbK, nb, Set.mem_ofPred_eq] at hx
      simp only [mem_preimage, mem_Icc]; omega

theorem finite_closure_nbK (y : ℤ) : (closure (nbK y)).Finite :=
  ((finite_Icc (y - 2) (y + 2)).preimage v_injective.injOn).subset
    fun x hx ↦ by
      rw [← mk_v x] at hx
      obtain ⟨a, ha, hn⟩ := mem_closure_iff.1 hx
      simp only [mem_nbK, nb, Set.mem_ofPred_eq, v_mk] at ha hn
      simp only [mem_preimage, mem_Icc]; omega

theorem specializes_mk {x : KhalimskyLine} {y : ℤ} (h : x ∈ nbK y) : x ⤳ mk y :=
  specializes_iff.2 h

/-- S000051 has P000010. -/
@[pibase_trait]
theorem semiregularSpace : SemiregularSpace KhalimskyLine := by
  refine ⟨range nbK, isTopologicalBasis_of_isOpen_of_nhds ?_ ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩; exact isOpen_nbK y
  · intro x u hx hu
    exact ⟨_, ⟨v x, rfl⟩, mem_nbK_self _, fun z hz ↦ (specializes_mk hz).mem_open hu hx⟩
  · rintro _ ⟨y, rfl⟩
    ext x
    change mk (v x) ∈ _ ↔ v x ∈ nb y
    rw [mem_interior_iff]
    generalize v x = n
    simp only [mem_closure_iff, mem_nbK, v_mk]
    constructor
    · intro h
      rcases Int.emod_two_eq_zero_or_one n with h2 | h2
      · obtain ⟨b, hb, hb'⟩ := h (n - 1) (Or.inr ⟨h2, Or.inl rfl⟩)
        obtain ⟨c, hc, hc'⟩ := h (n + 1) (Or.inr ⟨h2, Or.inr rfl⟩)
        simp only [nb, Set.mem_ofPred_eq] at *; omega
      · obtain ⟨b, hb, hb'⟩ := h n (Or.inl rfl)
        simp only [nb, Set.mem_ofPred_eq] at *; omega
    · intro hn a ha
      refine ⟨a, ?_, Or.inl rfl⟩
      simp only [nb, Set.mem_ofPred_eq] at *; omega

/-- S000051 has P000021 false. -/
@[pibase_trait]
theorem not_weaklyCountablyCompactSpace : ¬WeaklyCountablyCompactSpace KhalimskyLine := by
  intro h
  have hA : (v ⁻¹' {n | n % 2 = 0}).Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun n : ℤ ↦ mk (2 * n))
      (fun a b hab ↦ by simpa using congrArg v hab) fun n ↦ by simp
  obtain ⟨x, hx⟩ := h.exists_accPt _ hA
  obtain ⟨y, ⟨hy, hyA⟩, hne⟩ := accPt_iff_nhds.1 hx (nbK (v x))
    ((nhds_eq (v x)).symm ▸ mem_principal_self _)
  have hne' : v y ≠ v x := fun h ↦ hne (WithTopology.ofTopology_injective _ h)
  simp only [mem_nbK, nb, Set.mem_ofPred_eq, mem_preimage] at hy hyA
  omega

/-- S000051 has P000024. -/
@[pibase_trait]
theorem locallyRelativelyCompactSpace : LocallyRelativelyCompactSpace KhalimskyLine := by
  refine ⟨fun x ↦ ?_⟩
  change (𝓝 (mk (v x))).HasBasis _ _
  rw [Filter.hasBasis_iff]
  intro t
  refine ⟨fun ht ↦ ⟨nbK (v x), ⟨(isOpen_nbK _).mem_nhds (mem_nbK_self _),
    (finite_closure_nbK _).isCompact⟩, ?_⟩, fun ⟨s, ⟨hs, _⟩, hst⟩ ↦ mem_of_superset hs hst⟩
  rw [nhds_eq] at ht
  exact ht

/-- Translation by `2`. -/
def shift2 : C(KhalimskyLine, KhalimskyLine) where
  toFun x := mk (v x + 2)
  continuous_toFun := by
    refine continuous_def.2 fun s hs ↦ isOpen_iff.2 fun y hy h2 ↦ ?_
    have := isOpen_iff.1 hs (y + 2) hy (by omega)
    simp only [mem_preimage, v_mk]
    exact ⟨by convert this.1 using 2; ring, by convert this.2 using 2; ring⟩

/-- S000051 has P000089 false. -/
@[pibase_trait]
theorem not_fixedPointProperty : ¬FixedPointProperty KhalimskyLine := by
  intro h
  obtain ⟨x, hx⟩ := h.exists_fixed shift2
  have := congrArg v hx
  simp only [shift2, ContinuousMap.coe_mk, v_mk] at this; omega

/-- S000051 has P000094. -/
@[pibase_trait]
theorem locallyFiniteSpace : LocallyFiniteSpace KhalimskyLine :=
  ⟨fun x ↦ ⟨nbK (v x), (isOpen_nbK _).mem_nhds (mem_nbK_self _), finite_nbK _⟩⟩

/-- S000051 has P000145. -/
@[pibase_trait]
theorem stronglyParacompactSpace : StronglyParacompactSpace KhalimskyLine := by
  refine ⟨fun 𝒰 h𝒰 ↦ ⟨range nbK, ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · rintro _ ⟨y, rfl⟩; exact isOpen_nbK y
  · exact eq_univ_of_forall fun x ↦ ⟨_, ⟨v x, rfl⟩, mem_nbK_self _⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨U, hU, hyU⟩ := (h𝒰.2 ▸ mem_univ (mk y) : mk y ∈ ⋃₀ 𝒰)
    exact ⟨U, hU, fun z hz ↦ (specializes_mk hz).mem_open (h𝒰.1 U hU) hyU⟩
  · rintro _ ⟨y, rfl⟩
    refine ((finite_Icc (y - 2) (y + 2)).image nbK).subset ?_
    rintro _ ⟨⟨z, rfl⟩, ⟨w, hw1, hw2⟩⟩
    simp only [mem_nbK, nb, Set.mem_ofPred_eq] at hw1 hw2
    exact ⟨z, by simp only [mem_Icc]; omega, rfl⟩

/-- S000051 has P000181. -/
@[pibase_trait]
theorem countablyInfinite : CountablyInfinite KhalimskyLine where
  toCountable := Countable.of_equiv _ (WithTopology.equiv ℤ _).symm

/-- S000051 has P000205. -/
@[pibase_trait]
theorem cutPointSpace : CutPointSpace KhalimskyLine := by
  have hpre : PreconnectedSpace KhalimskyLine := by
    rw [preconnectedSpace_iff_clopen]
    intro s hs
    refine (eq_empty_or_nonempty s).imp id fun ⟨x, hx⟩ ↦ eq_univ_of_forall fun y ↦ ?_
    have hsucc : ∀ n, mk n ∈ s → mk (n + 1) ∈ s := fun n hn ↦ by
      rcases Int.emod_two_eq_zero_or_one n with h2 | h2
      · exact (isOpen_iff.1 hs.2 n hn h2).2
      · by_contra h
        have := (isOpen_iff.1 hs.1.isOpen_compl (n + 1) h (by omega)).1
        exact this (by simpa using hn)
    have hpred : ∀ n, mk n ∈ s → mk (n - 1) ∈ s := fun n hn ↦ by
      rcases Int.emod_two_eq_zero_or_one n with h2 | h2
      · exact (isOpen_iff.1 hs.2 n hn h2).1
      · by_contra h
        have := (isOpen_iff.1 hs.1.isOpen_compl (n - 1) h (by omega)).2
        exact this (by simpa using hn)
    change mk (v y) ∈ s
    induction v y using Int.inductionOn' (b := v x) with
    | zero => exact hx
    | succ k _ ih => exact hsucc k ih
    | pred k _ ih => exact hpred k ih
  refine { hpre with nonempty := ⟨mk 0⟩, not_isPreconnected := fun p hp ↦ ?_ }
  let q := v p
  let U : Set KhalimskyLine := v ⁻¹' {x | x < q ∨ (x = q ∧ q % 2 = 1)}
  let W : Set KhalimskyLine := v ⁻¹' {x | q < x ∨ (x = q ∧ q % 2 = 1)}
  have hU : IsOpen U := isOpen_iff.2 fun y hy h2 ↦ by
    simp only [U, mem_preimage, v_mk, Set.mem_ofPred_eq] at hy ⊢; omega
  have hW : IsOpen W := isOpen_iff.2 fun y hy h2 ↦ by
    simp only [W, mem_preimage, v_mk, Set.mem_ofPred_eq] at hy ⊢; omega
  obtain ⟨x, hx, hxU, hxW⟩ := hp U W hU hW (fun x hx ↦ by
      have : v x ≠ q := fun h ↦ hx (WithTopology.ofTopology_injective _ h)
      simp only [U, W, mem_union, mem_preimage, Set.mem_ofPred_eq]; omega)
    ⟨mk (q - 1), fun h ↦ by simpa [q] using congrArg v h, by
      simp only [U, mem_preimage, v_mk, Set.mem_ofPred_eq]; omega⟩
    ⟨mk (q + 1), fun h ↦ by simpa [q] using congrArg v h, by
      simp only [W, mem_preimage, v_mk, Set.mem_ofPred_eq]; omega⟩
  have : v x ≠ q := fun h ↦ hx (WithTopology.ofTopology_injective _ h)
  simp only [U, W, mem_preimage, Set.mem_ofPred_eq] at hxU hxW
  omega

/-- The radius function used to contract the Khalimsky line. -/
noncomputable def ρ (t : unitInterval) : ℝ := (1 - t) / t

theorem ρ_nonneg (t : unitInterval) : 0 ≤ ρ t := div_nonneg (sub_nonneg.2 t.2.2) t.2.1

/-- The clamp of `n` to `[-R, R]`. -/
def clamp (R n : ℤ) : ℤ := max (-R) (min n R)

/-- S000051 has P000199. We contract along the maps clamping to `[-R, R]`, where the radius `R`
runs through `0, 1, 2, …`, with even radii at isolated times and odd radii on open intervals. -/
@[pibase_trait]
theorem contractibleSpace : ContractibleSpace KhalimskyLine := by
  have : Nonempty KhalimskyLine := ⟨mk 0⟩
  rw [contractible_iff_id_nullhomotopic]
  let F : unitInterval × KhalimskyLine → KhalimskyLine := fun q ↦
    if (q.1 : ℝ) = 0 then q.2 else mk (clamp (⌊ρ q.1⌋ + ⌈ρ q.1⌉) (v q.2))
  have hval : Continuous fun q : unitInterval × KhalimskyLine ↦ (q.1 : ℝ) :=
    continuous_subtypeVal.comp continuous_fst
  have hF : Continuous F := by
    refine continuous_iff_continuousAt.2 fun q ↦ ?_
    obtain ⟨t, x⟩ := q
    unfold ContinuousAt
    rw [← mk_v (F (t, x)), nhds_eq, tendsto_principal]
    have hx : ∀ᶠ q' : unitInterval × KhalimskyLine in 𝓝 (t, x), v q'.2 ∈ nb (v x) :=
      continuous_snd.continuousAt.preimage_mem_nhds
        ((isOpen_nbK (v x)).mem_nhds (mem_nbK_self _))
    by_cases ht : (t : ℝ) = 0
    · set B := (v x).natAbs
      have h1 : ∀ᶠ q' : unitInterval × KhalimskyLine in 𝓝 (t, x), (q'.1 : ℝ) * (B + 2) < 1 :=
        (hval.mul continuous_const).continuousAt.eventually_lt continuousAt_const
          (by simp [ht])
      filter_upwards [hx, h1] with q' hq'x hq'1
      have hFq : F (t, x) = x := by simp only [F, ht, ite_true]
      rw [hFq]
      by_cases h0 : (q'.1 : ℝ) = 0
      · simp only [F, h0, ite_true]; exact hq'x
      · simp only [F, h0, ite_false, mem_nbK, v_mk]
        have hpos : 0 < (q'.1 : ℝ) := lt_of_le_of_ne q'.1.2.1 (Ne.symm h0)
        have h2 : ((B + 1 : ℤ) : ℝ) ≤ ρ q'.1 := by
          rw [ρ, le_div_iff₀ hpos]; push_cast; linarith
        have hfl : (B + 1 : ℤ) ≤ ⌊ρ q'.1⌋ := Int.le_floor.2 h2
        have hc : ⌊ρ q'.1⌋ ≤ ⌈ρ q'.1⌉ := Int.floor_le_ceil _
        simp only [nb, Set.mem_ofPred_eq] at hq'x ⊢
        simp only [clamp]
        omega
    · have hρ : ContinuousAt (fun q' : unitInterval × KhalimskyLine ↦ ρ q'.1) (t, x) :=
        ((continuous_const.sub hval).continuousAt).div hval.continuousAt ht
      have e1 : ∀ᶠ q' : unitInterval × KhalimskyLine in 𝓝 (t, x),
          ρ q'.1 < ((⌊ρ t⌋ + 1 : ℤ) : ℝ) :=
        hρ.eventually_lt continuousAt_const (by push_cast; exact Int.lt_floor_add_one _)
      have e2 : ∀ᶠ q' : unitInterval × KhalimskyLine in 𝓝 (t, x),
          ((⌈ρ t⌉ - 1 : ℤ) : ℝ) < ρ q'.1 :=
        continuousAt_const.eventually_lt hρ
          (by push_cast; linarith [Int.ceil_lt_add_one (ρ t)])
      have e3 : ∀ᶠ q' : unitInterval × KhalimskyLine in 𝓝 (t, x), (q'.1 : ℝ) ≠ 0 :=
        hval.continuousAt.eventually_ne ht
      filter_upwards [hx, e1, e2, e3] with q' hq'x h1 h2 h3
      simp only [F, ht, h3, ite_false, mem_nbK, v_mk]
      have a1 : ⌊ρ q'.1⌋ < ⌊ρ t⌋ + 1 := Int.floor_lt.2 h1
      have a2 : ⌈ρ q'.1⌉ ≤ ⌊ρ t⌋ + 1 := Int.ceil_le.2 h1.le
      have a3 : ⌈ρ t⌉ - 1 < ⌈ρ q'.1⌉ := Int.lt_ceil.2 h2
      have a4 : ⌈ρ t⌉ - 1 ≤ ⌊ρ q'.1⌋ := Int.le_floor.2 h2.le
      have b1 := Int.floor_le_ceil (ρ q'.1)
      have b2 := Int.ceil_le_floor_add_one (ρ q'.1)
      have b3 := Int.floor_le_ceil (ρ t)
      have b4 := Int.ceil_le_floor_add_one (ρ t)
      have b5 : 0 ≤ ⌊ρ q'.1⌋ := Int.floor_nonneg.2 (ρ_nonneg _)
      simp only [nb, Set.mem_ofPred_eq] at hq'x ⊢
      simp only [clamp]
      omega
  refine ⟨mk 0, ⟨{ toFun := F
                   continuous_toFun := hF
                   map_zero_left := fun x ↦ ?_
                   map_one_left := fun x ↦ ?_ }⟩⟩
  · simp [F]
  · simp [F, ρ, clamp]

end PiBase.KhalimskyLine
