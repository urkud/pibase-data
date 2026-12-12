module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.PseudonormalSpace
public import PiBase.Properties.HomogeneousSpace
public import PiBase.Properties.CardinalityEqContinuum
public import PiBase.Properties.MeagerSpace
public import PiBase.Properties.LocallyInjectivelyPathConnectedSpace
public import PiBase.Properties.InjectivelyPathConnectedSpace
public import PiBase.Properties.CountablyParacompactSpace
public import PiBase.Properties.MetacompactSpace
public import PiBase.Spaces.InterlockingInterval

/-!
# Traits of `InterlockingInterval` (S000046)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.InterlockingInterval

/-- The real number underlying a point of `InterlockingInterval`. -/
def v (x : InterlockingInterval) : ℝ := x.ofTopology.val

/-- The subbasic set `S_n = (0, 1/n) ∪ (n, n + 1)`, as a set of reals. -/
def T (n : ℕ) : Set ℝ := {x | x < 1 / (n : ℝ) ∨ ((n : ℝ) < x ∧ x < n + 1)}

/-- `R x y`: `y` belongs to every subbasic set `S_n` containing `x`. -/
def R (x y : ℝ) : Prop := ∀ n : ℕ, 1 ≤ n → x ∈ T n → y ∈ T n

lemma v_pos (x : InterlockingInterval) : 0 < v x := x.ofTopology.2.1

lemma v_ne (x : InterlockingInterval) (k : ℤ) : (k : ℝ) ≠ v x := x.ofTopology.2.2 k

/-- The point with value `r`. -/
def mk (r : ℝ) (h0 : 0 < r) (hk : ∀ k : ℤ, (k : ℝ) ≠ r) : InterlockingInterval :=
  WithTopology.toTopology _ ⟨r, h0, hk⟩

@[simp] lemma v_mk (r : ℝ) (h0 : 0 < r) (hk : ∀ k : ℤ, (k : ℝ) ≠ r) : v (mk r h0 hk) = r := rfl

lemma v_injective : Function.Injective v := fun _ _ h ↦
  WithTopology.ofTopology_injective _ (Subtype.ext h)

lemma not_int {r : ℝ} {n : ℤ} (h1 : (n : ℝ) < r) (h2 : r < n + 1) (k : ℤ) : (k : ℝ) ≠ r := by
  rintro rfl
  have : n < k := by exact_mod_cast h1
  have : k < n + 1 := by exact_mod_cast h2
  omega

lemma not_int' {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (k : ℤ) : (k : ℝ) ≠ r :=
  not_int (n := 0) (by simpa using h0) (by simpa using h1) k

lemma isOpen_T (n : ℕ) (hn : 1 ≤ n) : IsOpen {x : InterlockingInterval | v x ∈ T n} := by
  rw [WithTopology.isOpen_iff]
  exact isOpen_generateFrom_of_mem ⟨n, hn, rfl⟩

lemma lt_of_mem_T {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) (h : x ∈ T n) :
    (n : ℝ) < x + 1 / x := by
  have : 0 < 1 / x := by positivity
  rcases h with h | ⟨h, -⟩
  · have : (n : ℝ) < 1 / x := (lt_one_div hx (by positivity)).1 h
    linarith
  · linarith

/-- The set of points `y` with `R (v x) (v y)`; it is the smallest neighborhood of `x`. -/
def V (x : InterlockingInterval) : Set InterlockingInterval := {y | R (v x) (v y)}

lemma isOpen_V (x : InterlockingInterval) : IsOpen (V x) := by
  have hfin : {n : ℕ | 1 ≤ n ∧ v x ∈ T n}.Finite :=
    (Set.finite_lt_nat ⌈v x + 1 / v x⌉₊).subset fun n hn ↦
      Nat.lt_ceil.2 (lt_of_mem_T (v_pos x) hn.1 hn.2)
  have : V x = ⋂ n ∈ {n : ℕ | 1 ≤ n ∧ v x ∈ T n}, {y | v y ∈ T n} := by
    ext y; simp [V, R]
  rw [this]
  exact hfin.isOpen_biInter fun n hn ↦ isOpen_T n hn.1

/-- Open sets are exactly the sets closed upwards under `R`. -/
theorem isOpen_iff {U : Set InterlockingInterval} :
    IsOpen U ↔ ∀ x ∈ U, ∀ y, R (v x) (v y) → y ∈ U := by
  constructor
  · intro h x hx y hxy
    rw [WithTopology.isOpen_iff] at h
    have key : ∀ s : Set Carrier, GenerateOpen {S | ∃ n : ℕ, 1 ≤ n ∧ S = {x : Carrier |
        (x.val < 1 / (n : ℝ)) ∨ ((n : ℝ) < x.val ∧ x.val < n + 1)}} s →
        ∀ c ∈ s, ∀ d : Carrier, R c.1 d.1 → d ∈ s := by
      intro s hs
      induction hs with
      | basic s hs =>
        obtain ⟨n, hn, rfl⟩ := hs
        exact fun c hc d hcd ↦ hcd n hn hc
      | univ => simp
      | inter s t _ _ ihs iht => exact fun c hc d hcd ↦ ⟨ihs c hc.1 d hcd, iht c hc.2 d hcd⟩
      | sUnion S _ ih =>
        rintro c ⟨s, hs, hc⟩ d hcd
        exact ⟨s, hs, ih s hs c hc d hcd⟩
    exact key _ h x.ofTopology hx y.ofTopology hxy
  · intro h
    exact isOpen_iff_forall_mem_open.2 fun x hx ↦
      ⟨V x, fun y hy ↦ h x hx y hy, isOpen_V x, fun _ _ h ↦ h⟩

lemma V_subset {U : Set InterlockingInterval} (hU : IsOpen U) {x : InterlockingInterval}
    (hx : x ∈ U) : V x ⊆ U := fun y hy ↦ isOpen_iff.1 hU x hx y hy

/-- Small numbers lie in every subbasic set containing `x`. -/
lemma exists_R (x : InterlockingInterval) :
    ∃ N : ℕ, ∀ z : ℝ, 0 < z → z * N ≤ 1 → R (v x) z := by
  refine ⟨⌈v x + 1 / v x⌉₊, fun z hz hzN n hn hxn ↦ Or.inl ?_⟩
  have h1 := lt_of_mem_T (v_pos x) hn hxn
  have h2 := Nat.le_ceil (v x + 1 / v x)
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

/-- The point `1 / (k + 2)`. -/
noncomputable def pt (k : ℕ) : InterlockingInterval :=
  mk (1 / (k + 2)) (by positivity) (not_int' (by positivity) (by
    rw [div_lt_one (by positivity)]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]))

@[simp] lemma v_pt (k : ℕ) : v (pt k) = 1 / (k + 2) := rfl

lemma pt_mul_le {k N : ℕ} (h : N ≤ k) : v (pt k) * N ≤ 1 := by
  rw [v_pt, one_div, inv_mul_le_iff₀ (by positivity)]
  have : (N : ℝ) ≤ k := by exact_mod_cast h
  linarith

lemma R_pt (x : InterlockingInterval) : ∃ N : ℕ, ∀ k, N ≤ k → R (v x) (v (pt k)) := by
  obtain ⟨N, hN⟩ := exists_R x
  exact ⟨N, fun k hk ↦ hN _ (by rw [v_pt]; positivity) (pt_mul_le hk)⟩

/-- A point of `(n, n + 1)` lies in `S_m` only for `m = n`. -/
lemma eq_of_mem_T {x : ℝ} {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (h1 : (n : ℝ) < x)
    (h2 : x < n + 1) (h : x ∈ T m) : m = n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rcases h with h | ⟨h3, h4⟩
  · have : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hm'
    linarith
  · have : m < n + 1 := by exact_mod_cast (show (m : ℝ) < n + 1 by linarith)
    have : n < m + 1 := by exact_mod_cast (show (n : ℝ) < m + 1 by linarith)
    omega

lemma R_of_Ioo {x y : ℝ} {n : ℕ} (hn : 1 ≤ n) (h1 : (n : ℝ) < x) (h2 : x < n + 1)
    (hy : y ∈ T n) : R x y := fun _ hm hx ↦ (eq_of_mem_T hn hm h1 h2 hx) ▸ hy

lemma exists_mem_T (y : InterlockingInterval) : ∃ n : ℕ, 1 ≤ n ∧ v y ∈ T n := by
  rcases lt_or_gt_of_ne (v_ne y 1).symm with h | h
  · exact ⟨1, le_rfl, Or.inl (by simpa using h)⟩
  · refine ⟨⌊v y⌋₊, Nat.le_floor (by simpa using h.le), Or.inr ⟨?_, Nat.lt_floor_add_one _⟩⟩
    refine lt_of_le_of_ne (Nat.floor_le (v_pos y).le) fun h' ↦ v_ne y ⌊v y⌋₊ ?_
    exact_mod_cast h'

/-- The point `n + 1/2`. -/
noncomputable def half (n : ℕ) : InterlockingInterval :=
  mk (n + 1 / 2) (by positivity) (not_int (n := n) (by push_cast; linarith)
    (by push_cast; linarith))

@[simp] lemma v_half (n : ℕ) : v (half n) = n + 1 / 2 := rfl

/-- Every open set containing `n + 1/2` contains `S_n`. -/
lemma T_subset {U : Set InterlockingInterval} (hU : IsOpen U) {n : ℕ} (hn : 1 ≤ n)
    (h : half n ∈ U) : {y | v y ∈ T n} ⊆ U := fun y hy ↦
  isOpen_iff.1 hU _ h y (R_of_Ioo hn (by simp) (by simp; linarith) hy)

lemma half_mem_T {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) : v (half n) ∈ T m ↔ m = n := by
  refine ⟨eq_of_mem_T hn hm (by simp) (by simp; linarith), ?_⟩
  rintro rfl
  exact Or.inr ⟨by simp, by simp; linarith⟩

lemma exists_mem_of_cover {𝒰 : Set (Set InterlockingInterval)} (h : IsOpenSetCover 𝒰)
    (x : InterlockingInterval) : ∃ U ∈ 𝒰, x ∈ U := by
  have : x ∈ ⋃₀ 𝒰 := h.2.symm ▸ mem_univ x
  exact this

/-- The cover by the subbasic sets `S_n`. -/
def cov : Set (Set InterlockingInterval) := {S | ∃ n : ℕ, 1 ≤ n ∧ S = {y | v y ∈ T n}}

lemma isOpenSetCover_cov : IsOpenSetCover cov := by
  refine ⟨?_, eq_univ_of_forall fun y ↦ ?_⟩
  · rintro _ ⟨n, hn, rfl⟩
    exact isOpen_T n hn
  · obtain ⟨n, hn, hy⟩ := exists_mem_T y
    exact ⟨_, ⟨n, hn, rfl⟩, hy⟩

/-- The topology is continuous with respect to the Euclidean topology on the carrier. -/
lemma continuous_toTopology :
    Continuous (fun c : Carrier ↦ (WithTopology.toTopology _ c : InterlockingInterval)) := by
  rw [continuous_iff_coinduced_le]
  refine coinduced_mono (le_generateFrom ?_)
  rintro _ ⟨n, hn, rfl⟩
  have : IsOpen (Subtype.val ⁻¹' (Iio (1 / (n : ℝ)) ∪ Ioo (n : ℝ) (n + 1)) : Set Carrier) :=
    (isOpen_Iio.union isOpen_Ioo).preimage continuous_subtypeVal
  exact this

/-- An injective path through a "blob" of points that every relevant open set contains. -/
lemma exists_injective_path {Y : Type*} [TopologicalSpace Y] {x y : Y} (hxy : x ≠ y)
    (g : Ioo (0 : ℝ) 1 → Y) (hg : Function.Injective g) (hgx : ∀ t, g t ≠ x)
    (hgy : ∀ t, g t ≠ y)
    (hU : ∀ U : Set Y, IsOpen U → (x ∈ U ∨ y ∈ U ∨ ∃ t, g t ∈ U) → ∀ t, g t ∈ U) :
    ∃ γ : Path x y, Function.Injective γ := by
  classical
  let f : unitInterval → Y := fun s ↦
    if h : (s : ℝ) ∈ Ioo 0 1 then g ⟨s, h⟩ else if (s : ℝ) = 0 then x else y
  have h01 : ∀ r : unitInterval, r ≠ 0 → r ≠ 1 → (r : ℝ) ∈ Ioo 0 1 := fun r h0 h1 ↦ by
    have h0' := unitInterval.pos_iff_ne_zero.2 h0
    have h1' := unitInterval.lt_one_iff_ne_one.2 h1
    exact ⟨by exact_mod_cast h0', by exact_mod_cast h1'⟩
  have hcase : ∀ r : unitInterval, (r : ℝ) ∉ Ioo 0 1 → r = 0 ∨ r = 1 := fun r hr ↦ by
    by_contra! h
    exact hr (h01 r h.1 h.2)
  have hf0 : f 0 = x := by simp [f]
  have hf1 : f 1 = y := by simp [f]
  have hcont : Continuous f := by
    refine continuous_def.2 fun U hUo ↦ isOpen_iff_mem_nhds.2 fun s hs ↦ ?_
    have hall : ∀ t, g t ∈ U := by
      refine hU U hUo ?_
      simp only [mem_preimage, f] at hs
      split_ifs at hs with h1 h2
      · exact Or.inr (Or.inr ⟨_, hs⟩)
      · exact Or.inl hs
      · exact Or.inr (Or.inl hs)
    have key : {r : unitInterval | r = s ∨ (r : ℝ) ∈ Ioo 0 1} ∈ 𝓝 s := by
      by_cases hs0 : s = 0
      · have : s ≠ 1 := by rw [hs0]; exact zero_ne_one
        filter_upwards [isOpen_ne.mem_nhds this] with r hr
        by_cases hr0 : r = 0
        · exact Or.inl (hr0.trans hs0.symm)
        · exact Or.inr (h01 r hr0 hr)
      by_cases hs1 : s = 1
      · filter_upwards [isOpen_ne.mem_nhds hs0] with r hr
        by_cases hr1 : r = 1
        · exact Or.inl (hr1.trans hs1.symm)
        · exact Or.inr (h01 r hr hr1)
      · filter_upwards [isOpen_ne.mem_nhds hs0, isOpen_ne.mem_nhds hs1] with r hr0 hr1
        exact Or.inr (h01 r hr0 hr1)
    refine mem_of_superset key ?_
    rintro r (rfl | hr)
    · exact hs
    · simp only [mem_preimage, f, dite_eq_left hr]
      exact hall _
  refine ⟨⟨⟨f, hcont⟩, hf0, hf1⟩, fun a b hab ↦ ?_⟩
  change f a = f b at hab
  by_cases ha : (a : ℝ) ∈ Ioo 0 1 <;> by_cases hb : (b : ℝ) ∈ Ioo 0 1
  · simp only [f, dite_eq_left ha, dite_eq_left hb] at hab
    have h := congrArg Subtype.val (hg hab)
    exact Subtype.ext h
  · simp only [f, dite_eq_left ha] at hab
    rcases hcase b hb with rfl | rfl
    · exact absurd (hab.trans hf0) (hgx _)
    · exact absurd (hab.trans hf1) (hgy _)
  · simp only [f, dite_eq_left hb] at hab
    rcases hcase a ha with rfl | rfl
    · exact absurd (hab.symm.trans hf0) (hgx _)
    · exact absurd (hab.symm.trans hf1) (hgy _)
  · rcases hcase a ha with rfl | rfl <;> rcases hcase b hb with rfl | rfl
    · rfl
    · exact absurd (hf0.symm.trans (hab.trans hf1)) hxy
    · exact absurd (hf1.symm.trans (hab.trans hf0)) hxy.symm
    · rfl

/-- Any two points are joined through a blob of indistinguishable points lying in every open
set that contains one of them. -/
lemma key_path (x y : InterlockingInterval) : ∃ g : Ioo (0 : ℝ) 1 → InterlockingInterval,
    Function.Injective g ∧ (∀ t, g t ≠ x) ∧ (∀ t, g t ≠ y) ∧
    ∀ U : Set InterlockingInterval, IsOpen U → (x ∈ U ∨ y ∈ U ∨ ∃ t, g t ∈ U) →
      ∀ t, g t ∈ U := by
  obtain ⟨N, hN⟩ := exists_R x
  obtain ⟨M, hM⟩ := exists_R y
  obtain ⟨k, hNk, hMk, hxk, hyk⟩ : ∃ k : ℕ, N ≤ k ∧ M ≤ k ∧ 1 / v x ≤ k ∧ 1 / v y ≤ k :=
    ⟨N + M + ⌈1 / v x⌉₊ + ⌈1 / v y⌉₊, by omega, by omega,
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega)),
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega))⟩
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  set a : ℝ := 1 / (k + 2) with ha_def
  set b : ℝ := 1 / (k + 1) with hb_def
  have ha : 0 < a := by positivity
  have hab : a < b := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hb1 : b ≤ 1 := by rw [hb_def, div_le_one (by positivity)]; linarith
  let r : Ioo (0 : ℝ) 1 → ℝ := fun t ↦ a + t * (b - a)
  have hr : ∀ t, a < r t ∧ r t < b := fun t ↦
    ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
  let g : Ioo (0 : ℝ) 1 → InterlockingInterval := fun t ↦
    mk (r t) (ha.trans (hr t).1) (not_int' (ha.trans (hr t).1) ((hr t).2.trans_le hb1))
  have hRg : ∀ t s, R (v (g t)) (v (g s)) := by
    intro t s m hm h
    have ht := hr t
    have hs := hr s
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rcases h with h | ⟨h, -⟩
    · left
      have h1 : (m : ℝ) < k + 2 :=
        (one_div_lt_one_div (by positivity) (by positivity)).1 (ht.1.trans h)
      have h2 : (m : ℝ) ≤ k + 1 := by
        have : m < k + 2 := by exact_mod_cast h1
        exact_mod_cast (show m ≤ k + 1 by omega)
      calc v (g s) = r s := rfl
        _ < b := hs.2
        _ ≤ 1 / m := one_div_le_one_div_of_le (by positivity) h2
    · have : v (g t) = r t := rfl
      linarith
  have hsmall : ∀ (L : ℕ), L ≤ k → ∀ t, r t * L ≤ 1 := fun L hL t ↦ by
    have : (L : ℝ) ≤ k := by exact_mod_cast hL
    have hb0 : 0 ≤ b := by positivity
    calc r t * L ≤ b * L := by gcongr; exact (hr t).2.le
      _ ≤ b * (k + 1) := by gcongr; linarith
      _ = 1 := by rw [hb_def]; field_simp
  have hxb : ∀ z : InterlockingInterval, 1 / v z ≤ k → b ≤ v z := fun z hz ↦ by
    have := v_pos z
    rw [div_le_iff₀ this] at hz
    rw [hb_def, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨g, fun t s h ↦ ?_, fun t h ↦ ?_, fun t h ↦ ?_, fun U hU hxU t ↦ ?_⟩
  · have h' : r t = r s := congrArg v h
    have hba : b - a ≠ 0 := by linarith [sub_pos.2 hab]
    apply Subtype.ext
    have : (t : ℝ) * (b - a) = s * (b - a) := by simp only [r] at h'; linarith
    exact mul_right_cancel₀ hba this
  · have h' : r t = v x := congrArg v h
    linarith [(hr t).2, hxb x hxk]
  · have h' : r t = v y := congrArg v h
    linarith [(hr t).2, hxb y hyk]
  · rcases hxU with hxU | hyU | ⟨s, hs⟩
    · exact V_subset hU hxU (hN _ (ha.trans (hr t).1) (hsmall N hNk t))
    · exact V_subset hU hyU (hM _ (ha.trans (hr t).1) (hsmall M hMk t))
    · exact V_subset hU hs (hRg s t)

lemma injectivelyPathConnectedSpace_of_isOpen {U : Set InterlockingInterval} (hU : IsOpen U) :
    InjectivelyPathConnectedSpace U := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨g, hg, hgx, hgy, hgU⟩ := key_path x y
  refine exists_injective_path hxy (fun t ↦ ⟨g t, hgU U hU (Or.inl x.2) t⟩)
    (fun t s h ↦ hg (congrArg Subtype.val h)) (fun t h ↦ hgx t (congrArg Subtype.val h))
    (fun t h ↦ hgy t (congrArg Subtype.val h)) ?_
  intro W hW hW' t
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hW
  exact hgU O hO hW' t

/-- S000046 has P000027. -/
@[pibase_trait]
theorem secondCountableTopology : SecondCountableTopology InterlockingInterval := by
  rw [WithTopology.topology_eq_induced]
  have hc : Set.Countable {S | ∃ n : ℕ, 1 ≤ n ∧ S = {x : Carrier |
      x.val < 1 / (n : ℝ) ∨ ((n : ℝ) < x.val ∧ x.val < n + 1)}} :=
    (countable_range fun n : ℕ ↦ {x : Carrier |
      x.val < 1 / (n : ℝ) ∨ ((n : ℝ) < x.val ∧ x.val < n + 1)}).mono
      (by rintro _ ⟨n, -, rfl⟩; exact ⟨n, rfl⟩)
  exact @SecondCountableTopology.mk _ (induced WithTopology.ofTopology _)
    ⟨_, hc.image _, induced_generateFrom_eq⟩

/-- S000046 has P000031. -/
@[pibase_trait]
theorem metacompactSpace : MetacompactSpace InterlockingInterval := by
  refine ⟨fun 𝒰 h𝒰 ↦ ⟨cov, isOpenSetCover_cov, ?_, fun x ↦ ?_⟩⟩
  · rintro _ ⟨n, hn, rfl⟩
    obtain ⟨U, hU, hxU⟩ := exists_mem_of_cover h𝒰 (half n)
    exact ⟨U, hU, T_subset (h𝒰.1 U hU) hn hxU⟩
  · refine ((Set.finite_lt_nat ⌈v x + 1 / v x⌉₊).image fun n ↦ {y | v y ∈ T n}).subset ?_
    rintro _ ⟨⟨n, hn, rfl⟩, hx⟩
    exact ⟨n, Nat.lt_ceil.2 (lt_of_mem_T (v_pos x) hn hx), rfl⟩

/-- S000046 has P000032 false. -/
@[pibase_trait]
theorem not_countablyParacompactSpace : ¬CountablyParacompactSpace InterlockingInterval := by
  intro h
  obtain ⟨𝒱, h𝒱, href, hlf⟩ := h.exists_refinement cov isOpenSetCover_cov
    ((countable_range fun n : ℕ ↦ {y : InterlockingInterval | v y ∈ T n}).mono
      (by rintro _ ⟨n, -, rfl⟩; exact ⟨n, rfl⟩))
  have hmem : ∀ n : ℕ, {y | v y ∈ T (n + 1)} ∈ 𝒱 := by
    intro n
    obtain ⟨W, hW, hxW⟩ := exists_mem_of_cover h𝒱 (half (n + 1))
    obtain ⟨_, ⟨m, hm, rfl⟩, hWU⟩ := href W hW
    have h1 := T_subset (h𝒱.1 W hW) (by omega) hxW
    have h2 : m = n + 1 := (half_mem_T (by omega) hm).1 (hWU hxW)
    subst h2
    rwa [h1.antisymm hWU]
  obtain ⟨t, ht, hfin⟩ := hlf (pt 0)
  obtain ⟨N, hN⟩ := R_pt (pt 0)
  obtain ⟨O, hOt, hO, hpO⟩ := mem_nhds_iff.1 ht
  refine (Set.infinite_range_of_injective (f := fun n : ℕ ↦ (⟨_, hmem n⟩ : 𝒱)) ?_).mono ?_ hfin
  · intro a b hab
    have hab' : {y : InterlockingInterval | v y ∈ T (a + 1)} = {y | v y ∈ T (b + 1)} :=
      congrArg Subtype.val hab
    have h1 : half (a + 1) ∈ {y | v y ∈ T (b + 1)} :=
      by rw [← hab']; exact (half_mem_T (by omega) (by omega)).2 rfl
    have := (half_mem_T (by omega) (by omega)).1 h1
    omega
  · rintro _ ⟨n, rfl⟩
    refine ⟨pt (N + n), ?_, hOt (V_subset hO hpO (hN _ (by omega)))⟩
    show v (pt (N + n)) ∈ T (n + 1)
    left
    rw [v_pt, one_div_lt_one_div (by positivity) (by positivity)]
    push_cast
    linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]

/-- S000046 has P000038. -/
@[pibase_trait]
theorem injectivelyPathConnectedSpace : InjectivelyPathConnectedSpace InterlockingInterval := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨g, hg, hgx, hgy, hU⟩ := key_path x y
  exact exists_injective_path hxy g hg hgx hgy hU

/-- S000046 has P000039. -/
@[pibase_trait]
theorem preirreducibleSpace : PreirreducibleSpace InterlockingInterval := by
  refine ⟨fun u w hu hw ⟨x, _, hx⟩ ⟨y, _, hy⟩ ↦ ?_⟩
  obtain ⟨N, hN⟩ := R_pt x
  obtain ⟨M, hM⟩ := R_pt y
  exact ⟨pt (N + M), trivial, V_subset hu hx (hN _ (by omega)), V_subset hw hy (hM _ (by omega))⟩

/-- S000046 has P000043. -/
@[pibase_trait]
theorem locallyInjectivelyPathConnectedSpace :
    LocallyInjectivelyPathConnectedSpace InterlockingInterval :=
  ⟨isTopologicalBasis_of_isOpen_of_nhds (fun _ hU ↦ hU.1) fun _ U hx hU ↦
    ⟨U, ⟨hU, injectivelyPathConnectedSpace_of_isOpen hU⟩, hx, subset_rfl⟩⟩

/-- S000046 has P000056. -/
@[pibase_trait]
theorem meagerSpace : MeagerSpace InterlockingInterval := by
  have := preirreducibleSpace
  have hopen : ∀ n : ℕ, IsOpen {y : InterlockingInterval | v y < 1 / (n + 2)} := by
    intro n
    refine isOpen_iff.2 fun x hx y hxy ↦ ?_
    have hlt : (1 : ℝ) / (n + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hx' : v x < 1 := hx.trans hlt
    have h1 := hxy (n + 2) (by omega) (Or.inl (by push_cast; exact hx))
    have h2 := hxy 1 le_rfl (Or.inl (by rw [Nat.cast_one, div_one]; exact hx'))
    simp only [T, mem_ofPred_eq] at h1 h2
    push_cast at h1 h2
    rcases h1 with h1 | ⟨h1, -⟩
    · exact h1
    · rcases h2 with h2 | ⟨-, h2⟩ <;> linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  refine ⟨mem_residual_iff.2 ⟨range fun n : ℕ ↦ {y | v y < 1 / (n + 2)}, ?_, ?_,
    countable_range _, ?_⟩⟩
  · rintro _ ⟨n, rfl⟩
    exact hopen n
  · rintro _ ⟨n, rfl⟩
    refine (hopen n).dense ⟨pt (n + 1), ?_⟩
    show v (pt (n + 1)) < 1 / (n + 2)
    rw [v_pt, one_div_lt_one_div (by positivity) (by positivity)]
    push_cast
    linarith
  · intro y hy
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (v_pos y)
    have h1 : v y < 1 / (n + 2) := mem_sInter.1 hy _ ⟨n, rfl⟩
    have : 1 / ((n : ℝ) + 2) ≤ 1 / (n + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith

/-- S000046 has P000065. -/
@[pibase_trait]
theorem cardinalityEqContinuum : CardinalityEqContinuum InterlockingInterval := by
  refine ⟨le_antisymm ?_ ?_⟩
  · rw [Cardinal.mk_congr (WithTopology.equiv _ _), ← Cardinal.mk_real]
    exact Cardinal.mk_subtype_le _
  · rw [← Cardinal.mk_Ioo_real (zero_lt_one' ℝ)]
    refine Cardinal.mk_le_of_injective
      (f := fun r : Ioo (0 : ℝ) 1 ↦ mk r r.2.1 (not_int' r.2.1 r.2.2)) ?_
    intro a b h
    apply Subtype.ext
    simpa using congrArg v h

/-- S000046 has P000086 false. -/
@[pibase_trait]
theorem not_homogeneousSpace : ¬HomogeneousSpace InterlockingInterval := by
  rintro ⟨h⟩
  obtain ⟨φ, hφ⟩ := h (half 1) (pt 1)
  have hQ : ∀ y, half 1 ⤳ y → y ⤳ half 1 := by
    intro y hy
    obtain ⟨n, hn, hyn⟩ := exists_mem_T y
    have : n = 1 :=
      (half_mem_T le_rfl hn).1 (specializes_iff_forall_open.1 hy _ (isOpen_T n hn) hyn)
    subst this
    exact specializes_iff_forall_open.2 fun s hs hps ↦ T_subset hs le_rfl hps hyn
  have h1 : pt 1 ⤳ half 1 := specializes_iff_forall_open.2 fun s hs hps ↦
    T_subset hs le_rfl hps (Or.inl (by norm_num [v_pt]))
  have h2 : ¬ half 1 ⤳ pt 1 := fun h ↦ by
    have := specializes_iff_forall_open.1 h _ (isOpen_T 2 (by norm_num))
      (Or.inl (by norm_num [v_pt]))
    rcases this with h | ⟨h, -⟩ <;> norm_num [v_half] at h
  apply h2
  have h3 : φ (half 1) ⤳ φ (φ.symm (half 1)) := by rw [hφ, φ.apply_symm_apply]; exact h1
  have h4 : half 1 ⤳ φ.symm (half 1) := by simpa using h3.map φ.symm.continuous
  have h5 := (hQ _ h4).map φ.continuous
  rwa [φ.apply_symm_apply, hφ] at h5

/-- S000046 has P000090. -/
@[pibase_trait]
theorem alexandrovDiscrete : AlexandrovDiscrete InterlockingInterval :=
  ⟨fun _ hS ↦ isOpen_iff.2 fun x hx y hxy ↦ mem_sInter.2 fun s hs ↦
    isOpen_iff.1 (hS s hs) x (hx s hs) y hxy⟩

/-- S000046 has P000165. -/
@[pibase_trait]
theorem pseudonormalSpace : PseudonormalSpace InterlockingInterval := by
  refine ⟨fun H U hH hHc _ _ ↦ ⟨∅, isOpen_empty, ?_, by simp⟩⟩
  intro y hy
  exfalso
  obtain ⟨n, hn, hyn⟩ := exists_mem_T y
  have hsub : Ioo (n : ℝ) (n + 1) ⊆ v '' H := by
    intro r hr
    have hr0 : 0 < r := by linarith [hr.1, (n.cast_nonneg : (0 : ℝ) ≤ n)]
    refine ⟨mk r hr0 (not_int (n := n) (by exact_mod_cast hr.1) (by exact_mod_cast hr.2)),
      ?_, rfl⟩
    by_contra hm
    exact (isOpen_iff.1 hHc.isOpen_compl _ hm y (R_of_Ioo hn hr.1 hr.2 hyn)) hy
  have hc := (hH.image v).mono hsub
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real (by linarith)] at hc
  exact absurd hc (not_le.2 Cardinal.aleph0_lt_continuum)

/-- S000046 has P000199. -/
@[pibase_trait]
theorem contractibleSpace : ContractibleSpace InterlockingInterval := by
  have : Nonempty InterlockingInterval := ⟨pt 0⟩
  rw [contractible_iff_id_nullhomotopic]
  let H : unitInterval × InterlockingInterval → InterlockingInterval := fun q ↦
    if h : 0 < (q.1 : ℝ) then
      mk (q.1 / 3) (by positivity) (not_int' (by positivity) (by linarith [q.1.2.2]))
    else q.2
  have hH : Continuous H := by
    refine continuous_iff_continuousAt.2 fun q ↦ ?_
    by_cases hq : 0 < (q.1 : ℝ)
    · let G : unitInterval × InterlockingInterval → InterlockingInterval := fun q' ↦
        mk (max (q'.1 / 3) (q.1 / 6)) (lt_max_of_lt_right (by positivity))
          (not_int' (lt_max_of_lt_right (by positivity))
            (max_lt (by linarith [q'.1.2.2]) (by linarith [q.1.2.2])))
      have hG : Continuous G := continuous_toTopology.comp (Continuous.subtype_mk
        (((continuous_subtypeVal.comp continuous_fst).div_const 3).max continuous_const) _)
      refine hG.continuousAt.congr ?_
      have hopen : IsOpen {q' : unitInterval × InterlockingInterval | (q.1 : ℝ) / 2 < q'.1} :=
        isOpen_lt continuous_const (continuous_subtypeVal.comp continuous_fst)
      filter_upwards [hopen.mem_nhds (show (q.1 : ℝ) / 2 < q.1 by linarith)] with q' hq'
      have hq'0 : 0 < (q'.1 : ℝ) := by linarith [show (q.1 : ℝ) / 2 < q'.1 from hq']
      apply v_injective
      simp only [G, H, dite_eq_left hq'0, v_mk]
      exact max_eq_left (by linarith [show (q.1 : ℝ) / 2 < q'.1 from hq'])
    · have hHq : H q = q.2 := by simp only [H, dite_eq_right hq]
      have hq0 : (q.1 : ℝ) = 0 := le_antisymm (not_lt.1 hq) q.1.2.1
      refine (nhds_basis_opens _).tendsto_right_iff.2 fun O ⟨hqO, hO⟩ ↦ ?_
      rw [hHq] at hqO
      obtain ⟨N, hN⟩ := exists_R q.2
      have h1 : {q' : unitInterval × InterlockingInterval | (q'.1 : ℝ) * N < 1} ∈ 𝓝 q :=
        (isOpen_lt ((continuous_subtypeVal.comp continuous_fst).mul continuous_const)
          continuous_const).mem_nhds (by simp [hq0])
      have h2 : {q' : unitInterval × InterlockingInterval | q'.2 ∈ V q.2} ∈ 𝓝 q :=
        ((isOpen_V _).preimage continuous_snd).mem_nhds fun _ _ h ↦ h
      filter_upwards [h1, h2] with q' hq'1 hq'2
      by_cases h : 0 < (q'.1 : ℝ)
      · simp only [H, dite_eq_left h]
        refine V_subset hO hqO (hN _ (div_pos h (by norm_num)) ?_)
        have : (q'.1 : ℝ) / 3 * N = q'.1 * N / 3 := by ring
        rw [v_mk, this]
        linarith
      · simp only [H, dite_eq_right h]
        exact V_subset hO hqO hq'2
  have hy : ∀ x, H (1, x) = mk (1 / 3) (by norm_num) (not_int' (by norm_num) (by norm_num)) :=
    fun x ↦ v_injective (by simp [H])
  have h0 : ∀ x, H (0, x) = x := fun x ↦ by simp [H]
  exact ⟨_, ⟨{ toFun := H, continuous_toFun := hH, map_zero_left := h0, map_one_left := hy }⟩⟩

end PiBase.InterlockingInterval
