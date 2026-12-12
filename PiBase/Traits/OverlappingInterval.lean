module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.HereditarilyParacompactSpace
public import PiBase.Properties.HasGenericPoint
public import PiBase.Properties.MarkovRothbergerSpace
public import PiBase.Properties.HasIsolatedPoint
public import PiBase.Properties.FixedPointProperty
public import PiBase.Properties.SoberSpace
public import PiBase.Properties.LocallyInjectivelyPathConnectedSpace
public import PiBase.Properties.InjectivelyPathConnectedSpace
public import PiBase.Spaces.OverlappingInterval

/-!
# Traits of `OverlappingInterval` (S000045)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.OverlappingInterval

/-! ### Basic API -/

/-- The real number underlying a point of `OverlappingInterval`. -/
def v (x : OverlappingInterval) : ℝ := x.ofTopology.val

lemma v_mem (x : OverlappingInterval) : -1 ≤ v x ∧ v x ≤ 1 := x.ofTopology.2

/-- The point with value `r`. -/
def mk (r : ℝ) (h : -1 ≤ r ∧ r ≤ 1) : OverlappingInterval := WithTopology.toTopology _ ⟨r, h⟩

@[simp] lemma v_mk (r : ℝ) (h : -1 ≤ r ∧ r ≤ 1) : v (mk r h) = r := rfl

lemma v_injective : Function.Injective v := fun _ _ h ↦
  WithTopology.ofTopology_injective _ (Subtype.ext h)

/-- The point `0`. -/
def zero : OverlappingInterval := mk 0 ⟨by norm_num, by norm_num⟩

/-- The point `-1`. -/
def m1 : OverlappingInterval := mk (-1) ⟨le_rfl, by norm_num⟩

/-- The point `1`. -/
def p1 : OverlappingInterval := mk 1 ⟨by norm_num, le_rfl⟩

@[simp] lemma v_zero : v zero = 0 := rfl
@[simp] lemma v_m1 : v m1 = -1 := rfl
@[simp] lemma v_p1 : v p1 = 1 := rfl

/-- `a` lies between `0` and `b`. -/
def Btw (a b : ℝ) : Prop := (0 ≤ a ∧ a ≤ b) ∨ (b ≤ a ∧ a ≤ 0)

lemma btw_zero (b : ℝ) : Btw (v zero) b := by
  rcases le_total 0 b with h | h
  · exact Or.inl ⟨le_rfl, by simpa using h⟩
  · exact Or.inr ⟨by simpa using h, le_rfl⟩

/-- Every open set is "star-shaped" with respect to `0`. -/
def Star (U : Set OverlappingInterval) : Prop := ∀ x ∈ U, ∀ y, Btw (v y) (v x) → y ∈ U

/-- Every open set is open in the Euclidean sense. -/
def EOpen (U : Set OverlappingInterval) : Prop :=
  ∀ x ∈ U, ∃ ε > 0, ∀ y, |v y - v x| < ε → y ∈ U

lemma isOpen_lt {b : ℝ} (hb : 0 < b) : IsOpen {x : OverlappingInterval | v x < b} := by
  rw [WithTopology.isOpen_iff]
  exact isOpen_generateFrom_of_mem (Or.inl ⟨b, hb, rfl⟩)

lemma isOpen_gt {a : ℝ} (ha : a < 0) : IsOpen {x : OverlappingInterval | a < v x} := by
  rw [WithTopology.isOpen_iff]
  exact isOpen_generateFrom_of_mem (Or.inr ⟨a, ha, rfl⟩)

theorem star_eopen {U : Set OverlappingInterval} (hU : IsOpen U) : Star U ∧ EOpen U := by
  rw [WithTopology.isOpen_iff] at hU
  have key : ∀ s : Set Carrier, GenerateOpen
      ({S | ∃ b : ℝ, 0 < b ∧ S = {x : Carrier | x.val < b}} ∪
        {S | ∃ a : ℝ, a < 0 ∧ S = {x : Carrier | a < x.val}}) s →
      (∀ c ∈ s, ∀ d : Carrier, Btw d.1 c.1 → d ∈ s) ∧
        (∀ c ∈ s, ∃ ε > 0, ∀ d : Carrier, |d.1 - c.1| < ε → d ∈ s) := by
    intro s hs
    induction hs with
    | basic s hs =>
      rcases hs with ⟨b, hb, rfl⟩ | ⟨a, ha, rfl⟩
      · refine ⟨fun c hc d hd ↦ ?_, fun c hc ↦ ⟨b - c.1, sub_pos.2 hc, fun d hd ↦ ?_⟩⟩
        · have hc' : c.1 < b := hc
          show d.1 < b
          rcases hd with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
        · have := (abs_lt.1 hd).2
          show d.1 < b
          linarith
      · refine ⟨fun c hc d hd ↦ ?_, fun c hc ↦ ⟨c.1 - a, sub_pos.2 hc, fun d hd ↦ ?_⟩⟩
        · have hc' : a < c.1 := hc
          show a < d.1
          rcases hd with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
        · have := (abs_lt.1 hd).1
          show a < d.1
          linarith
    | univ => exact ⟨fun _ _ _ _ ↦ trivial, fun _ _ ↦ ⟨1, one_pos, fun _ _ ↦ trivial⟩⟩
    | inter s t _ _ ihs iht =>
      refine ⟨fun c hc d hd ↦ ⟨ihs.1 c hc.1 d hd, iht.1 c hc.2 d hd⟩, fun c hc ↦ ?_⟩
      obtain ⟨ε₁, hε₁, h₁⟩ := ihs.2 c hc.1
      obtain ⟨ε₂, hε₂, h₂⟩ := iht.2 c hc.2
      exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun d hd ↦
        ⟨h₁ d (hd.trans_le (min_le_left _ _)), h₂ d (hd.trans_le (min_le_right _ _))⟩⟩
    | sUnion S _ ih =>
      refine ⟨?_, ?_⟩
      · rintro c ⟨s, hs, hc⟩ d hd
        exact ⟨s, hs, (ih s hs).1 c hc d hd⟩
      · rintro c ⟨s, hs, hc⟩
        obtain ⟨ε, hε, h⟩ := (ih s hs).2 c hc
        exact ⟨ε, hε, fun d hd ↦ ⟨s, hs, h d hd⟩⟩
  refine ⟨fun x hx y hy ↦ (key _ hU).1 x.ofTopology hx y.ofTopology hy, fun x hx ↦ ?_⟩
  obtain ⟨ε, hε, h⟩ := (key _ hU).2 x.ofTopology hx
  exact ⟨ε, hε, fun y hy ↦ h y.ofTopology hy⟩

lemma zero_mem {U : Set OverlappingInterval} (hU : IsOpen U) (hne : U.Nonempty) : zero ∈ U :=
  let ⟨x, hx⟩ := hne
  (star_eopen hU).1 x hx zero (btw_zero _)

/-- A star-shaped Euclidean-open set contains an interval around `0` and `x`. -/
lemma exists_interval {U : Set OverlappingInterval} (hU : Star U ∧ EOpen U)
    {x : OverlappingInterval} (hx : x ∈ U) :
    ∃ δ > 0, ∀ y, min (v x) 0 - δ < v y → v y < max (v x) 0 + δ → y ∈ U := by
  obtain ⟨hS, hE⟩ := hU
  have h0 : zero ∈ U := hS x hx zero (btw_zero _)
  obtain ⟨ε₀, hε₀, h₀⟩ := hE zero h0
  obtain ⟨εₓ, hεₓ, hₓ⟩ := hE x hx
  refine ⟨min ε₀ εₓ, lt_min hε₀ hεₓ, fun y h1 h2 ↦ ?_⟩
  have hd0 := min_le_left ε₀ εₓ
  have hdx := min_le_right ε₀ εₓ
  by_cases hb : Btw (v y) (v x)
  · exact hS x hx y hb
  simp only [Btw, not_or, not_and, not_le] at hb
  have hz : ∀ y, |v y| < ε₀ → y ∈ U := fun y hy ↦ h₀ y (by simpa using hy)
  rcases le_total 0 (v x) with hx0 | hx0 <;> rcases le_total 0 (v y) with hy0 | hy0
  · rw [max_eq_left hx0] at h2
    have := hb.1 hy0
    exact hₓ y (abs_lt.2 ⟨by linarith, by linarith⟩)
  · rw [min_eq_right hx0] at h1
    rcases hy0.lt_or_eq with hy0 | hy0
    · exact hz y (abs_lt.2 ⟨by linarith, by linarith⟩)
    · exact absurd (hb.1 hy0.ge) (by linarith)
  · rw [max_eq_right hx0] at h2
    rcases hy0.lt_or_eq with hy0 | hy0
    · exact hz y (abs_lt.2 ⟨by linarith, by linarith⟩)
    · exact absurd (hb.2 (by linarith)) (by linarith)
  · rw [min_eq_left hx0] at h1
    have : v y < v x := by
      by_contra! h
      exact absurd (hb.2 h) (by linarith)
    exact hₓ y (abs_lt.2 ⟨by linarith, by linarith⟩)

/-- Conversely, star-shaped Euclidean-open sets are open. -/
lemma isOpen_of {U : Set OverlappingInterval} (hU : Star U ∧ EOpen U) : IsOpen U := by
  refine isOpen_iff_forall_mem_open.2 fun x hx ↦ ?_
  obtain ⟨δ, hδ, h⟩ := exists_interval hU hx
  refine ⟨{y | min (v x) 0 - δ < v y ∧ v y < max (v x) 0 + δ}, fun y hy ↦ h y hy.1 hy.2,
    (isOpen_gt (show min (v x) 0 - δ < 0 by linarith [min_le_right (v x) 0])).inter
      (isOpen_lt (show 0 < max (v x) 0 + δ by linarith [le_max_right (v x) 0])),
    ⟨by linarith [min_le_left (v x) 0], by linarith [le_max_left (v x) 0]⟩⟩

theorem isOpen_iff {U : Set OverlappingInterval} : IsOpen U ↔ Star U ∧ EOpen U :=
  ⟨star_eopen, isOpen_of⟩

/-- The reflection `x ↦ -x`. -/
def neg (x : OverlappingInterval) : OverlappingInterval :=
  mk (-v x) ⟨by linarith [(v_mem x).2], by linarith [(v_mem x).1]⟩

@[simp] lemma v_neg (x : OverlappingInterval) : v (neg x) = -v x := rfl

@[simp] lemma neg_neg' (x : OverlappingInterval) : neg (neg x) = x :=
  v_injective (by simp)

@[simp] lemma neg_zero' : neg zero = zero := v_injective (by simp)

lemma continuous_neg' : Continuous neg := by
  refine continuous_def.2 fun U hU ↦ isOpen_of ⟨fun x hx y hy ↦ ?_, fun x hx ↦ ?_⟩
  · refine (star_eopen hU).1 _ hx _ ?_
    simp only [v_neg]
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
  · obtain ⟨ε, hε, h⟩ := (star_eopen hU).2 _ hx
    refine ⟨ε, hε, fun y hy ↦ h _ ?_⟩
    rw [v_neg, v_neg, ← abs_neg]
    convert hy using 2
    ring

lemma neg_surjective : Function.Surjective neg := fun y ↦ ⟨neg y, neg_neg' y⟩

/-- The topology is coarser than the Euclidean topology. -/
lemma continuous_toTopology :
    Continuous (fun c : Carrier ↦ (WithTopology.toTopology _ c : OverlappingInterval)) := by
  rw [continuous_iff_coinduced_le]
  refine coinduced_mono (le_generateFrom ?_)
  rintro _ (⟨b, -, rfl⟩ | ⟨a, -, rfl⟩)
  · have : IsOpen (Subtype.val ⁻¹' Iio b : Set Carrier) :=
      isOpen_Iio.preimage continuous_subtypeVal
    exact this
  · have : IsOpen (Subtype.val ⁻¹' Ioi a : Set Carrier) :=
      isOpen_Ioi.preimage continuous_subtypeVal
    exact this

lemma mem_closure_of_btw {x y : OverlappingInterval} (h : Btw (v x) (v y)) :
    y ∈ closure {x} :=
  mem_closure_iff.2 fun _ ho hy ↦ ⟨x, (star_eopen ho).1 y hy x h, rfl⟩

lemma closure_zero : closure {zero} = univ :=
  eq_univ_of_forall fun y ↦ mem_closure_of_btw (btw_zero (v y))

/-- A compact set: everything between two of its points. -/
lemma isCompact_of_bounds {K : Set OverlappingInterval} {m M : OverlappingInterval}
    (hm : m ∈ K) (hM : M ∈ K)
    (hK : ∀ y ∈ K, v m ≤ v y ∧ v y ≤ v M) : IsCompact K := by
  refine isCompact_of_finite_subcover fun U hU hcov ↦ ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hm)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hM)
  classical
  refine ⟨{i, j}, fun y hy ↦ ?_⟩
  rcases le_total (v y) 0 with h | h
  · exact mem_iUnion₂.2 ⟨i, by simp, (star_eopen (hU i)).1 m hi y (Or.inr ⟨(hK y hy).1, h⟩)⟩
  · exact mem_iUnion₂.2 ⟨j, by simp, (star_eopen (hU j)).1 M hj y (Or.inl ⟨h, (hK y hy).2⟩)⟩

/-- The straight segment from `x` to `y`. -/
noncomputable def seg (x y : OverlappingInterval) : Path x y where
  toFun t := WithTopology.toTopology _ ⟨v x + t * (v y - v x), by
    have := v_mem x; have := v_mem y; have := t.2.1; have := t.2.2
    constructor <;> nlinarith [mul_nonneg t.2.1 (show 0 ≤ v y + 1 by linarith),
      mul_nonneg (sub_nonneg.2 t.2.2) (show 0 ≤ v x + 1 by linarith),
      mul_nonneg t.2.1 (show 0 ≤ 1 - v y by linarith),
      mul_nonneg (sub_nonneg.2 t.2.2) (show 0 ≤ 1 - v x by linarith)]⟩
  continuous_toFun := continuous_toTopology.comp (Continuous.subtype_mk
    (continuous_const.add (continuous_subtypeVal.mul continuous_const)) _)
  source' := v_injective (by simp [v])
  target' := v_injective (by simp [v])

lemma v_seg (x y : OverlappingInterval) (t : unitInterval) :
    v (seg x y t) = v x + t * (v y - v x) := rfl

lemma seg_injective {x y : OverlappingInterval} (hxy : x ≠ y) :
    Function.Injective (seg x y) := fun a b h ↦ by
  have h' := congrArg v h
  rw [v_seg, v_seg] at h'
  have hd : v y - v x ≠ 0 := sub_ne_zero.2 fun e ↦ hxy (v_injective e.symm)
  exact Subtype.ext (mul_right_cancel₀ hd (by linarith))

lemma seg_mem {U : Set OverlappingInterval} (hU : IsOpen U) {x y : OverlappingInterval}
    (hx : x ∈ U) (hy : y ∈ U) (t : unitInterval) : seg x y t ∈ U := by
  have hS := (star_eopen hU).1
  have h1 := t.2.1
  have h2 := t.2.2
  have hz := v_seg x y t
  rcases le_total (v x) (v y) with hxy | hxy
  · have ha : (0 : ℝ) ≤ t * (v y - v x) := by nlinarith
    have hb : (t : ℝ) * (v y - v x) ≤ v y - v x := by nlinarith
    rcases le_total 0 (v (seg x y t)) with h0 | h0
    · exact hS y hy _ (Or.inl ⟨h0, by linarith⟩)
    · exact hS x hx _ (Or.inr ⟨by linarith, h0⟩)
  · have ha : (t : ℝ) * (v y - v x) ≤ 0 := by nlinarith
    have hb : v y - v x ≤ (t : ℝ) * (v y - v x) := by nlinarith
    rcases le_total 0 (v (seg x y t)) with h0 | h0
    · exact hS x hx _ (Or.inl ⟨h0, by linarith⟩)
    · exact hS y hy _ (Or.inr ⟨by linarith, h0⟩)

lemma injectivelyPathConnectedSpace_of_isOpen {U : Set OverlappingInterval} (hU : IsOpen U) :
    InjectivelyPathConnectedSpace U := by
  refine ⟨fun x y hxy ↦ ?_⟩
  let γ : Path x y :=
    { toFun := fun t ↦ ⟨seg x y t, seg_mem hU x.2 y.2 t⟩
      continuous_toFun := (seg (x : OverlappingInterval) y).continuous.subtype_mk _
      source' := Subtype.ext (seg (x : OverlappingInterval) y).source
      target' := Subtype.ext (seg (x : OverlappingInterval) y).target }
  refine ⟨γ, fun a b h ↦ ?_⟩
  exact seg_injective (fun h' ↦ hxy (Subtype.ext h')) (congrArg Subtype.val h)

/-- A closed set of positive points has a generic point (its minimum). -/
lemma generic_of_pos {S : Set OverlappingInterval} (hS : IsClosed S) (hne : S.Nonempty)
    (hpos : ∀ y ∈ S, 0 < v y) : ∃ x, IsGenericPoint x S := by
  have hbdd : BddBelow (v '' S) := ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact (hpos y hy).le⟩
  set s := sInf (v '' S) with hs
  have hs0 : 0 ≤ s := le_csInf (hne.image v) (by rintro _ ⟨y, hy, rfl⟩; exact (hpos y hy).le)
  obtain ⟨y0, hy0⟩ := hne
  have hs1 : s ≤ 1 := (csInf_le hbdd ⟨y0, hy0, rfl⟩).trans (v_mem y0).2
  set p := mk s ⟨by linarith, hs1⟩
  have hvp : v p = s := rfl
  have hp : p ∈ S := by
    by_contra hp
    obtain ⟨ε, hε, h⟩ := (star_eopen hS.isOpen_compl).2 p hp
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (Set.Nonempty.image v ⟨y0, hy0⟩) (show s < s + ε by linarith)
    have := csInf_le hbdd ⟨y, hy, rfl⟩
    exact h y (abs_lt.2 ⟨by linarith, by linarith⟩) hy
  refine ⟨p, isGenericPoint_def.2 ((closure_minimal (singleton_subset_iff.2 hp) hS).antisymm
    fun y hy ↦ mem_closure_of_btw (Or.inl ⟨hs0, csInf_le hbdd ⟨y, hy, rfl⟩⟩))⟩

lemma t0Space : T0Space OverlappingInterval := by
  refine ⟨fun x y h ↦ ?_⟩
  have hs := inseparable_iff_forall_isOpen.1 h
  by_contra hne
  have hv : v x ≠ v y := fun e ↦ hne (v_injective e)
  have key : ∀ a b : OverlappingInterval, v a < v b →
      ¬ ∀ s : Set OverlappingInterval, IsOpen s → (a ∈ s ↔ b ∈ s) := fun a b hab hs ↦ by
    by_cases ha : v a < 0
    · exact lt_irrefl (v a) ((hs _ (isOpen_gt ha)).2 hab)
    · exact lt_irrefl (v b) ((hs _ (isOpen_lt (show 0 < v b by linarith))).1 hab)
  rcases lt_or_gt_of_ne hv with h1 | h1
  · exact key x y h1 hs
  · exact key y x h1 fun s hs' ↦ (hs s hs').symm

lemma quasiSober : QuasiSober OverlappingInterval := by
  refine ⟨fun {S} hS hSc ↦ ?_⟩
  by_cases h0 : zero ∈ S
  · exact ⟨zero, isGenericPoint_def.2 ((closure_minimal (singleton_subset_iff.2 h0) hSc).antisymm
      fun y _ ↦ mem_closure_of_btw (btw_zero (v y)))⟩
  obtain ⟨ε, hε, hε'⟩ := (star_eopen hSc.isOpen_compl).2 zero h0
  have hsplit : (∀ y ∈ S, 0 < v y) ∨ (∀ y ∈ S, v y < 0) := by
    by_contra! hc
    obtain ⟨⟨p, hp, hp0⟩, ⟨q, hq, hq0⟩⟩ := hc
    obtain ⟨z, hzS, hz1, hz2⟩ := hS.2 _ _ (isOpen_lt hε) (isOpen_gt (neg_lt_zero.2 hε))
      ⟨p, hp, show v p < ε by linarith⟩ ⟨q, hq, show -ε < v q by linarith⟩
    have hz1' : v z < ε := hz1
    have hz2' : -ε < v z := hz2
    exact hε' z (abs_lt.2 ⟨by simp; linarith, by simp; linarith⟩) hzS
  rcases hsplit with hpos | hneg
  · exact generic_of_pos hSc hS.1 hpos
  · obtain ⟨y0, hy0⟩ := hS.1
    obtain ⟨p, hp⟩ := generic_of_pos (S := neg ⁻¹' S) (hSc.preimage continuous_neg')
      ⟨neg y0, by simpa using hy0⟩ fun y hy ↦ by have := hneg _ hy; simp at this; linarith
    refine ⟨neg p, ?_⟩
    have := hp.image continuous_neg'
    rwa [image_preimage_eq S neg_surjective, hSc.closure_eq] at this

lemma fixed_aux (f : C(OverlappingInterval, OverlappingInterval)) (hc : 0 ≤ v (f zero)) :
    ∃ x, f x = x := by
  rcases hc.eq_or_lt with hc | hc
  · exact ⟨zero, v_injective (by rw [v_zero]; exact hc.symm)⟩
  have hge : ∀ x, v (f zero) ≤ v (f x) := by
    intro x
    by_contra! hx
    have := (star_eopen ((isOpen_lt hc).preimage f.continuous)).1 x hx zero (btw_zero _)
    exact lt_irrefl _ (show v (f zero) < v (f zero) from this)
  have hmono : ∀ x y, 0 ≤ v y → v y ≤ v x → v (f y) ≤ v (f x) := by
    intro x y hy hyx
    by_contra! h
    have hb : 0 < v (f y) := hc.trans_le (hge y)
    have := (star_eopen ((isOpen_lt hb).preimage f.continuous)).1 x h y (Or.inl ⟨hy, hyx⟩)
    exact lt_irrefl _ (show v (f y) < v (f y) from this)
  set A := v '' {x | 0 ≤ v x ∧ v x ≤ v (f x)}
  have hz : zero ∈ {x | 0 ≤ v x ∧ v x ≤ v (f x)} := ⟨by simp, by simpa using hc.le⟩
  have hA : A.Nonempty := ⟨_, zero, hz, rfl⟩
  have hbdd : BddAbove A := ⟨1, by rintro _ ⟨x, -, rfl⟩; exact (v_mem x).2⟩
  set s := sSup A
  have hs0 : 0 ≤ s := by simpa using le_csSup hbdd ⟨zero, hz, rfl⟩
  have hs1 : s ≤ 1 := csSup_le hA (by rintro _ ⟨x, -, rfl⟩; exact (v_mem x).2)
  set p := mk s ⟨by linarith, hs1⟩
  have hvp : v p = s := rfl
  have h1 : s ≤ v (f p) := csSup_le hA (by
    rintro _ ⟨x, ⟨hx0, hx⟩, rfl⟩
    exact hx.trans (hmono p x hx0 (hvp ▸ le_csSup hbdd ⟨x, ⟨hx0, hx⟩, rfl⟩)))
  have h2 : v (f p) ≤ s := le_csSup hbdd
    ⟨f p, ⟨hc.le.trans (hge p), hmono (f p) p (hvp ▸ hs0) (hvp ▸ h1)⟩, rfl⟩
  exact ⟨p, v_injective (le_antisymm h2 h1)⟩

/-- S000045 has P000013 false. -/
@[pibase_trait]
theorem not_normalSpace : ¬NormalSpace OverlappingInterval := by
  intro h
  have hc1 : IsClosed {x : OverlappingInterval | v x = -1} := by
    rw [← isOpen_compl_iff]
    convert isOpen_gt (a := -1) (by norm_num) using 1
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq]
    exact ⟨fun hx ↦ lt_of_le_of_ne (v_mem x).1 (Ne.symm hx), fun hx h ↦ by linarith⟩
  have hc2 : IsClosed {x : OverlappingInterval | v x = 1} := by
    rw [← isOpen_compl_iff]
    convert isOpen_lt (b := 1) (by norm_num) using 1
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq]
    exact ⟨fun hx ↦ lt_of_le_of_ne (v_mem x).2 hx, fun hx h ↦ by linarith⟩
  obtain ⟨U, W, hU, hW, h1, h2, hd⟩ := h.normal _ _ hc1 hc2
    (Set.disjoint_left.2 fun x (h1 : v x = -1) (h2 : v x = 1) ↦ by linarith)
  exact Set.disjoint_left.1 hd (zero_mem hU ⟨m1, h1 (show v m1 = -1 from rfl)⟩)
    (zero_mem hW ⟨p1, h2 (show v p1 = 1 from rfl)⟩)

/-- S000045 has P000016. -/
@[pibase_trait]
theorem compactSpace : CompactSpace OverlappingInterval :=
  ⟨isCompact_of_bounds (mem_univ m1) (mem_univ p1)
    fun y _ ↦ by simpa using v_mem y⟩

/-- S000045 has P000027. -/
@[pibase_trait]
theorem secondCountableTopology : SecondCountableTopology OverlappingInterval := by
  have hB : IsTopologicalBasis {W : Set OverlappingInterval | ∃ a b : ℚ, (a : ℝ) < 0 ∧
      0 < (b : ℝ) ∧ W = {y | (a : ℝ) < v y ∧ v y < b}} := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun x U hx hU ↦ ?_
    · rintro _ ⟨a, b, ha, hb, rfl⟩
      exact (isOpen_gt ha).inter (isOpen_lt hb)
    · obtain ⟨δ, hδ, h⟩ := exists_interval (star_eopen hU) hx
      obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show min (v x) 0 - δ < min (v x) 0 by linarith)
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show max (v x) 0 < max (v x) 0 + δ by linarith)
      exact ⟨_, ⟨a, b, ha2.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hb1, rfl⟩,
        ⟨ha2.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hb1⟩,
        fun y hy ↦ h y (ha1.trans hy.1) (hy.2.trans hb2)⟩
  exact hB.secondCountableTopology
    ((countable_range fun p : ℚ × ℚ ↦ {y : OverlappingInterval | (p.1 : ℝ) < v y ∧ v y < p.2}).mono
      (by rintro _ ⟨a, b, -, -, rfl⟩; exact ⟨(a, b), rfl⟩))

/-- S000045 has P000038. -/
@[pibase_trait]
theorem injectivelyPathConnectedSpace : InjectivelyPathConnectedSpace OverlappingInterval :=
  ⟨fun _ _ hxy ↦ ⟨seg _ _, seg_injective hxy⟩⟩

/-- S000045 has P000043. -/
@[pibase_trait]
theorem locallyInjectivelyPathConnectedSpace :
    LocallyInjectivelyPathConnectedSpace OverlappingInterval :=
  ⟨isTopologicalBasis_of_isOpen_of_nhds (fun _ hU ↦ hU.1) fun _ U hx hU ↦
    ⟨U, ⟨hU, injectivelyPathConnectedSpace_of_isOpen hU⟩, hx, subset_rfl⟩⟩

/-- S000045 has P000073. -/
@[pibase_trait]
theorem soberSpace : SoberSpace OverlappingInterval :=
  { toQuasiSober := quasiSober, toT0Space := t0Space }

/-- S000045 has P000075 false. -/
@[pibase_trait]
theorem not_spectralSpace : ¬SpectralSpace OverlappingInterval := by
  intro h
  obtain ⟨V, ⟨hVo, hVc⟩, h0V, hVU⟩ :=
    (PrespectralSpace.isTopologicalBasis (X := OverlappingInterval)).exists_subset_of_mem_open
      (show zero ∈ {x : OverlappingInterval | v x < 1 / 2} by simp) (isOpen_lt (by norm_num))
  obtain ⟨ε, hε, hεV⟩ := (star_eopen hVo).2 zero h0V
  have hbdd : BddAbove (v '' V) := ⟨1, by rintro _ ⟨y, -, rfl⟩; exact (v_mem y).2⟩
  set s := sSup (v '' V)
  have hpos : 0 < s := by
    set δ := min (ε / 2) (1 / 4)
    have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ1 : δ ≤ 1 / 4 := min_le_right _ _
    have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
    have hm : mk δ ⟨by linarith, by linarith⟩ ∈ V :=
      hεV _ (by rw [v_mk, v_zero, sub_zero, abs_of_pos hδ]; exact hδε)
    exact hδ.trans_le (le_csSup hbdd ⟨_, hm, rfl⟩)
  have hlt : ∀ y ∈ V, v y < s := by
    intro y hy
    refine lt_of_le_of_ne (le_csSup hbdd ⟨y, hy, rfl⟩) fun he ↦ ?_
    obtain ⟨η, hη, hηV⟩ := (star_eopen hVo).2 y hy
    have hy2 : v y < 1 / 2 := hVU hy
    set η' := min (η / 2) (1 / 4)
    have hη' : 0 < η' := lt_min (by linarith) (by norm_num)
    have hη'1 : η' ≤ 1 / 4 := min_le_right _ _
    have hη'η : η' < η := (min_le_left _ _).trans_lt (by linarith)
    have hm : mk (v y + η') ⟨by linarith [(v_mem y).1], by linarith⟩ ∈ V :=
      hηV _ (by rw [v_mk, add_sub_cancel_left, abs_of_pos hη']; exact hη'η)
    have := le_csSup hbdd ⟨_, hm, rfl⟩
    rw [v_mk] at this
    linarith
  let W : ℕ → Set OverlappingInterval := fun n ↦ {y | v y < s - s / (n + 2)}
  have hW : ∀ n : ℕ, s / (n + 2) < s := fun n ↦
    div_lt_self hpos (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  obtain ⟨n, hn⟩ := hVc.elim_directed_cover W
    (fun n ↦ isOpen_lt (by linarith [hW n]))
    (fun y hy ↦ by
      have hd : 0 < s - v y := sub_pos.2 (hlt y hy)
      obtain ⟨n, hn⟩ := exists_nat_gt (s / (s - v y))
      rw [div_lt_iff₀ hd] at hn
      refine mem_iUnion.2 ⟨n, show v y < s - s / (n + 2) from ?_⟩
      have : s / (n + 2) < s - v y := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      linarith)
    (Monotone.directed_le fun a b hab y (hy : v y < s - s / (a + 2)) ↦ by
      show v y < s - s / (b + 2)
      have : s / ((b : ℝ) + 2) ≤ s / (a + 2) :=
        div_le_div_of_nonneg_left hpos.le (by positivity : (0 : ℝ) < a + 2)
          (by have : (a : ℝ) ≤ b := by exact_mod_cast hab
              linarith)
      linarith)
  have : s ≤ s - s / (n + 2) :=
    csSup_le ⟨_, ⟨zero, h0V, rfl⟩⟩ (by rintro _ ⟨y, hy, rfl⟩; exact (hn hy).le)
  have : 0 < s / ((n : ℝ) + 2) := by positivity
  linarith

/-- S000045 has P000089. -/
@[pibase_trait]
theorem fixedPointProperty : FixedPointProperty OverlappingInterval := by
  refine ⟨fun f ↦ ?_⟩
  rcases le_total 0 (v (f zero)) with h | h
  · exact fixed_aux f h
  · let g : C(OverlappingInterval, OverlappingInterval) :=
      ⟨fun x ↦ neg (f (neg x)), continuous_neg'.comp (f.continuous.comp continuous_neg')⟩
    obtain ⟨x, hx⟩ := fixed_aux g (by simp [g]; linarith)
    exact ⟨neg x, by simpa [g] using congrArg neg hx⟩

/-- S000045 has P000130. -/
@[pibase_trait]
theorem locallyCompactSpace : LocallyCompactSpace OverlappingInterval := by
  refine ⟨fun x n hn ↦ ?_⟩
  obtain ⟨U, hUn, hU, hxU⟩ := mem_nhds_iff.1 hn
  obtain ⟨δ, hδ, h⟩ := exists_interval (star_eopen hU) hxU
  have hm0 : min (v x) 0 ≤ 0 := min_le_right _ _
  have hM0 : 0 ≤ max (v x) 0 := le_max_right _ _
  have hmx : min (v x) 0 ≤ v x := min_le_left _ _
  have hxM : v x ≤ max (v x) 0 := le_max_left _ _
  have hm1 : -1 ≤ min (v x) 0 := le_min (v_mem x).1 (by norm_num)
  have hM1 : max (v x) 0 ≤ 1 := max_le (v_mem x).2 (by norm_num)
  set m := min (v x) 0
  set M := max (v x) 0
  refine ⟨{y | m - δ / 2 ≤ v y ∧ v y ≤ M + δ / 2}, ?_,
    fun y ⟨hy1, hy2⟩ ↦ hUn (h y (by linarith) (by linarith)), ?_⟩
  · refine mem_of_superset (((isOpen_gt (show m - δ / 2 < 0 by linarith)).inter
      (isOpen_lt (show 0 < M + δ / 2 by linarith))).mem_nhds ⟨show m - δ / 2 < v x by linarith,
        show v x < M + δ / 2 by linarith⟩)
      fun y hy ↦ ⟨hy.1.le, hy.2.le⟩
  · refine isCompact_of_bounds (m := mk (max (m - δ / 2) (-1))
        ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩)
      (M := mk (min (M + δ / 2) 1) ⟨le_min (by linarith) (by norm_num), min_le_right _ _⟩)
      ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩
      ⟨le_min (by linarith) (by linarith), min_le_left _ _⟩
      fun y hy ↦ ⟨max_le hy.1 (v_mem y).1, le_min hy.2 (v_mem y).2⟩

/-- S000045 has P000139 false. -/
@[pibase_trait]
theorem not_hasIsolatedPoint : ¬HasIsolatedPoint OverlappingInterval := by
  rintro ⟨x, hx⟩
  have h0 : zero ∈ ({x} : Set OverlappingInterval) := zero_mem hx ⟨x, rfl⟩
  obtain ⟨ε, hε, h⟩ := (star_eopen hx).2 zero h0
  set δ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hm := h (mk δ ⟨by linarith, by linarith⟩)
    (by rw [v_mk, v_zero, sub_zero, abs_of_pos hδ]; exact hδε)
  have := congrArg v ((mem_singleton_iff.1 hm).trans (mem_singleton_iff.1 h0).symm)
  rw [v_mk, v_zero] at this
  linarith

/-- S000045 has P000152. -/
@[pibase_trait]
theorem markovRothbergerSpace : MarkovRothbergerSpace OverlappingInterval := by
  classical
  let p : ℕ → OverlappingInterval := fun n ↦ if n = 0 then m1 else p1
  let σ : ℕ → Set (Set OverlappingInterval) → Set (Set OverlappingInterval) := fun n 𝒰 ↦
    if h : ∃ U ∈ 𝒰, p n ∈ U then {h.choose} else ∅
  refine ⟨⟨σ, fun n 𝒰 ↦ ?_, fun 𝒰 h𝒰 ↦ ?_⟩⟩
  · simp only [σ]
    split_ifs with h
    · exact ⟨singleton_subset_iff.2 h.choose_spec.1, subsingleton_singleton⟩
    · exact ⟨empty_subset _, subsingleton_empty⟩
  · have hex : ∀ n, ∃ U ∈ 𝒰 n, p n ∈ U := fun n ↦ by
      have : p n ∈ ⋃₀ 𝒰 n := (h𝒰 n).2.symm ▸ mem_univ _
      exact this
    have hσ : ∀ n, σ n (𝒰 n) = {(hex n).choose} := fun n ↦ by
      simp only [σ, dite_eq_left (hex n)]
    have hmem : ∀ n, (hex n).choose ∈ ⋃ k, σ k (𝒰 k) := fun n ↦
      mem_iUnion.2 ⟨n, by rw [hσ]; exact mem_singleton _⟩
    refine ⟨fun U hU ↦ ?_, eq_univ_of_forall fun y ↦ ?_⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hU
      rw [hσ, mem_singleton_iff] at hn
      exact hn ▸ (h𝒰 n).1 _ (hex n).choose_spec.1
    · rcases le_total (v y) 0 with hy | hy
      · exact ⟨_, hmem 0, (star_eopen ((h𝒰 0).1 _ (hex 0).choose_spec.1)).1 _
          (hex 0).choose_spec.2 y (Or.inr ⟨by simpa [p] using (v_mem y).1, hy⟩)⟩
      · exact ⟨_, hmem 1, (star_eopen ((h𝒰 1).1 _ (hex 1).choose_spec.1)).1 _
          (hex 1).choose_spec.2 y (Or.inl ⟨hy, by simpa [p] using (v_mem y).2⟩)⟩

/-- S000045 has P000201. -/
@[pibase_trait]
theorem hasGenericPoint : HasGenericPoint OverlappingInterval :=
  ⟨⟨zero, isGenericPoint_def.2 closure_zero⟩⟩

/-- S000045 has P000216 false. -/
@[pibase_trait]
theorem not_hereditarilyParacompactSpace : ¬HereditarilyParacompactSpace OverlappingInterval := by
  intro h
  let S : Set OverlappingInterval := {y | v y < 1}
  have := h.paracompact S
  let s : ℕ → Set S := fun n ↦ Subtype.val ⁻¹' {y : OverlappingInterval | v y < 1 - 1 / (n + 2)}
  have hlt : ∀ n : ℕ, (1 : ℝ) / (n + 2) < 1 := fun n ↦ by
    rw [div_lt_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  have hs_open : ∀ n, IsOpen (s n) := fun n ↦
    (isOpen_lt (by linarith [hlt n])).preimage continuous_subtypeVal
  have hcov : ⋃ n, s n = univ := eq_univ_of_forall fun y ↦ by
    have hy : v y < 1 := y.2
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
    refine mem_iUnion.2 ⟨n, show v y < 1 - 1 / (n + 2) from ?_⟩
    have : (1 : ℝ) / (n + 2) ≤ 1 / (n + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  obtain ⟨β, t, hto, htc, hlf, href⟩ := ParacompactSpace.locallyFinite_refinement ℕ s hs_open hcov
  let zS : S := ⟨zero, show v zero < 1 by simp⟩
  obtain ⟨W, hW, hfin⟩ := hlf zS
  have hF : {b | (t b).Nonempty}.Finite := hfin.subset fun b ⟨y, hy⟩ ↦ by
    obtain ⟨O, hO, hOt⟩ := isOpen_induced_iff.1 (hto b)
    rw [← hOt] at hy
    have : zero ∈ O := zero_mem hO ⟨_, hy⟩
    refine ⟨zS, ?_, mem_of_mem_nhds hW⟩
    rw [← hOt]
    exact this
  choose a ha using href
  obtain ⟨N, hN⟩ := (hF.image a).bddAbove
  have hN1 : (1 : ℝ) / (N + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [N.cast_nonneg (α := ℝ)])
  have hNpos : (0 : ℝ) < 1 / (N + 2) := by positivity
  let y : S := ⟨mk (1 - 1 / (N + 2)) ⟨by linarith, by linarith⟩,
    show 1 - 1 / ((N : ℝ) + 2) < 1 by linarith⟩
  obtain ⟨b, hb⟩ := mem_iUnion.1 (htc.symm ▸ mem_univ y : y ∈ ⋃ b, t b)
  have hab : a b ≤ N := hN ⟨b, ⟨y, hb⟩, rfl⟩
  have hy : 1 - 1 / ((N : ℝ) + 2) < 1 - 1 / (a b + 2) := ha b hb
  have hab' : ((a b : ℕ) : ℝ) ≤ N := by exact_mod_cast hab
  have : (1 : ℝ) / (N + 2) ≤ 1 / (a b + 2) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

end PiBase.OverlappingInterval
