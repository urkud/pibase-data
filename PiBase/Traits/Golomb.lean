module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.HasCutPoint
public import PiBase.Properties.CountablyInfinite
public import PiBase.Properties.CountablyManySelfMaps
public import PiBase.Properties.FixedPointProperty
public import PiBase.Properties.HomogeneousSpace
public import PiBase.Properties.LocallyMetrizableSpace
public import PiBase.Properties.StronglyConnectedSpace
public import PiBase.Properties.BiconnectedSpace
public import PiBase.Properties.SemiregularSpace
public import PiBase.Spaces.Golomb

/-!
# Traits of `Golomb` (S000052)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.Golomb

/-- The positive integer corresponding to a point of the Golomb space. -/
def v (x : Golomb) : ℕ := (WithTopology.ofTopology x).1

/-- The point of the Golomb space corresponding to a positive integer. -/
def mk (n : ℕ) (h : 1 ≤ n) : Golomb := WithTopology.toTopology _ ⟨n, h⟩

@[simp] theorem v_mk (n : ℕ) (h : 1 ≤ n) : v (mk n h) = n := rfl

theorem one_le_v (x : Golomb) : 1 ≤ v x := (WithTopology.ofTopology x).2

theorem v_injective : Function.Injective v := fun _ _ h ↦
  WithTopology.ofTopology_injective _ (Subtype.ext h)

/-- The arithmetic progression `b + aℤ` in the Golomb space. -/
def G (a b : ℕ) : Set Golomb := {x | v x ≡ b [MOD a]}

theorem mem_G {a b : ℕ} {x : Golomb} : x ∈ G a b ↔ v x ≡ b [MOD a] := Iff.rfl

theorem isOpen_G {a b : ℕ} (ha : 0 < a) (hab : Nat.Coprime a b) : IsOpen (G a b) := by
  rw [WithTopology.isOpen_iff]
  exact isOpen_generateFrom_of_mem ⟨a, b, ha, hab, rfl⟩

theorem coprime_of_modEq {a b n : ℕ} (h : n ≡ b [MOD a]) (hab : Nat.Coprime a b) :
    Nat.Coprime a n := by
  rw [Nat.coprime_comm, Nat.Coprime, h.gcd_eq]; exact Nat.coprime_comm.1 hab

theorem mem_nhds_iff {x : Golomb} {s : Set Golomb} :
    s ∈ 𝓝 x ↔ ∃ a, 0 < a ∧ Nat.Coprime a (v x) ∧ G a (v x) ⊆ s := by
  constructor
  · intro hs
    obtain ⟨U, hUs, hU, hxU⟩ := _root_.mem_nhds_iff.1 hs
    rw [WithTopology.isOpen_iff] at hU
    suffices H : ∀ y ∈ WithTopology.toTopology _ ⁻¹' U, ∃ a, 0 < a ∧ Nat.Coprime a y.1 ∧
        {z : Golomb.Carrier | z.1 ≡ y.1 [MOD a]} ⊆ WithTopology.toTopology _ ⁻¹' U by
      obtain ⟨a, ha, hc, hsub⟩ := H _ hxU
      exact ⟨a, ha, hc, fun z hz ↦ hUs (hsub hz)⟩
    generalize WithTopology.toTopology _ ⁻¹' U = S at hU
    induction hU with
    | basic S hS =>
      obtain ⟨a, b, ha, hab, rfl⟩ := hS
      intro y hy
      exact ⟨a, ha, coprime_of_modEq hy hab, fun z hz ↦ Nat.ModEq.trans hz hy⟩
    | univ => exact fun y _ ↦ ⟨1, one_pos, Nat.coprime_one_left _, subset_univ _⟩
    | inter S T _ _ hS hT =>
      rintro y ⟨hyS, hyT⟩
      obtain ⟨a, ha, hca, hsa⟩ := hS y hyS
      obtain ⟨b, hb, hcb, hsb⟩ := hT y hyT
      exact ⟨a * b, Nat.mul_pos ha hb, Nat.coprime_mul_iff_left.2 ⟨hca, hcb⟩, fun z hz ↦
        ⟨hsa (Nat.ModEq.of_mul_right b hz), hsb (Nat.ModEq.of_mul_left a hz)⟩⟩
    | sUnion F _ hF =>
      rintro y ⟨S, hSF, hyS⟩
      obtain ⟨a, ha, hc, hsub⟩ := hF S hSF y hyS
      exact ⟨a, ha, hc, hsub.trans (subset_sUnion_of_mem hSF)⟩
  · rintro ⟨a, ha, hc, hsub⟩
    exact mem_of_superset ((isOpen_G ha hc).mem_nhds (Nat.ModEq.refl _)) hsub

theorem nhds_basis (x : Golomb) :
    (𝓝 x).HasBasis (fun a ↦ 0 < a ∧ Nat.Coprime a (v x)) (fun a ↦ G a (v x)) :=
  ⟨fun _ ↦ mem_nhds_iff.trans (by simp only [and_assoc])⟩

theorem isOpen_iff {s : Set Golomb} :
    IsOpen s ↔ ∀ x ∈ s, ∃ a, 0 < a ∧ Nat.Coprime a (v x) ∧ G a (v x) ⊆ s := by
  rw [isOpen_iff_mem_nhds]
  exact forall₂_congr fun _ _ ↦ mem_nhds_iff

/-- Chinese remainder theorem producing a positive solution. -/
theorem exists_crt {m a r s : ℕ} (hm : 0 < m) (ha : 0 < a) (h : r ≡ s [MOD Nat.gcd m a]) :
    ∃ k, 1 ≤ k ∧ k ≡ r [MOD m] ∧ k ≡ s [MOD a] := by
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder' (n := m) (m := a) h
  refine ⟨k + m * a, by nlinarith, ?_, ?_⟩
  · simpa [Nat.ModEq, Nat.add_mul_mod_self_left] using hk1
  · simpa [Nat.ModEq, Nat.add_mul_mod_self_right] using hk2

/-- A sufficient condition for a point to lie in the closure of `G a b`. -/
theorem mem_closure_G {a b g : ℕ} {w : Golomb} (ha : 0 < a) (hw : v w ≡ b [MOD g])
    (h : ∀ m, Nat.Coprime m (v w) → Nat.gcd m a ∣ g) : w ∈ closure (G a b) := by
  rw [mem_closure_iff_nhds_basis (nhds_basis w)]
  rintro m ⟨hm, hmw⟩
  obtain ⟨k, hk1, hkm, hka⟩ := exists_crt hm ha (Nat.ModEq.of_dvd (h m hmw) hw)
  exact ⟨mk k hk1, hka, hkm⟩

theorem mem_closure_G_of_dvd {a b : ℕ} {w : Golomb} (ha : 0 < a) (hw : a ∣ v w) :
    w ∈ closure (G a b) :=
  mem_closure_G (g := 1) ha (Nat.modEq_one) fun m hm ↦ by
    rw [Nat.Coprime.gcd_eq_one (Nat.Coprime.coprime_dvd_right hw hm)]

theorem modEq_of_mem_closure {a b q : ℕ} {y : Golomb} (hy : y ∈ closure (G a b)) (hq : q ∣ a)
    (hq0 : 0 < q) (hc : Nat.Coprime q (v y)) : v y ≡ b [MOD q] := by
  obtain ⟨z, hz, hzy⟩ := (mem_closure_iff_nhds_basis (nhds_basis y)).1 hy q ⟨hq0, hc⟩
  exact hzy.symm.trans (Nat.ModEq.of_dvd hq hz)

theorem exists_dvd_mem_closure {U : Set Golomb} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ a, 0 < a ∧ ∀ w, a ∣ v w → w ∈ closure U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨a, ha, -, hsub⟩ := isOpen_iff.1 hU x hx
  exact ⟨a, ha, fun w hw ↦ closure_mono hsub (mem_closure_G_of_dvd ha hw)⟩

/-- The closures of two nonempty open sets meet at all multiples of some number. -/
theorem exists_mem_closure_inter {U V : Set Golomb} (hU : IsOpen U) (hV : IsOpen V)
    (hUne : U.Nonempty) (hVne : V.Nonempty) :
    ∃ c, 0 < c ∧ ∀ w, c ∣ v w → w ∈ closure U ∩ closure V := by
  obtain ⟨a, ha, hUa⟩ := exists_dvd_mem_closure hU hUne
  obtain ⟨b, hb, hVb⟩ := exists_dvd_mem_closure hV hVne
  exact ⟨a * b, Nat.mul_pos ha hb, fun w hw ↦
    ⟨hUa w (dvd_trans (dvd_mul_right a b) hw), hVb w (dvd_trans (dvd_mul_left b a) hw)⟩⟩

/-- A map preserving divisibility and congruences is continuous. -/
theorem continuous_of_modEq (f : Golomb → Golomb) (h1 : ∀ x, v x ∣ v (f x))
    (h2 : ∀ x y d, v y ≡ v x [MOD d] → v (f y) ≡ v (f x) [MOD d]) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  refine ((nhds_basis x).tendsto_iff (nhds_basis (f x))).2 fun d ⟨hd, hdc⟩ ↦
    ⟨d, ⟨hd, Nat.Coprime.coprime_dvd_right (h1 x) hdc⟩, fun y hy ↦ h2 x y d hy⟩

/-- S000052 has P000003. -/
@[pibase_trait]
theorem t2Space : T2Space Golomb := by
  refine ⟨fun x y hxy ↦ ?_⟩
  have hne : v x ≠ v y := fun h ↦ hxy (v_injective h)
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (v x + v y + 1)
  have hx : v x < p := by omega
  have hy : v y < p := by omega
  have cop : ∀ n, 1 ≤ n → n < p → Nat.Coprime p n := fun n h1 h2 ↦
    hp.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt h1 h2)
  refine ⟨G p (v x), G p (v y), isOpen_G hp.pos (cop _ (one_le_v x) hx),
    isOpen_G hp.pos (cop _ (one_le_v y) hy), Nat.ModEq.refl _, Nat.ModEq.refl _, ?_⟩
  refine Set.disjoint_left.2 fun z hzx hzy ↦ hne ?_
  have := (mem_G.1 hzx).symm.trans (mem_G.1 hzy)
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

/-- S000052 has P000004 false. -/
@[pibase_trait]
theorem not_t25Space : ¬T25Space Golomb := by
  intro h
  have hne : mk 1 le_rfl ≠ mk 2 (by norm_num) := fun h ↦ by simpa using congrArg v h
  have hd := T25Space.t2_5 hne
  rw [((nhds_basis _).lift' (monotone_closure _)).disjoint_iff
    ((nhds_basis _).lift' (monotone_closure _))] at hd
  obtain ⟨a, ⟨ha, -⟩, b, ⟨hb, -⟩, hab⟩ := hd
  exact Set.disjoint_left.1 hab (show mk (a * b) (Nat.mul_pos ha hb) ∈ _ from
    mem_closure_G_of_dvd ha (by simp)) (mem_closure_G_of_dvd hb (by simp))

/-- S000052 has P000027. -/
@[pibase_trait]
theorem secondCountableTopology : SecondCountableTopology Golomb := by
  have hB : IsTopologicalBasis {s : Set Golomb | ∃ a b, 0 < a ∧ Nat.Coprime a b ∧ s = G a b} :=
    isTopologicalBasis_of_isOpen_of_nhds (by rintro _ ⟨a, b, ha, hab, rfl⟩; exact isOpen_G ha hab)
      fun x u hx hu ↦ by
        obtain ⟨a, ha, hc, hsub⟩ := isOpen_iff.1 hu x hx
        exact ⟨G a (v x), ⟨a, v x, ha, hc, rfl⟩, Nat.ModEq.refl _, hsub⟩
  refine hB.secondCountableTopology ((countable_range fun p : ℕ × ℕ ↦ G p.1 p.2).mono ?_)
  rintro _ ⟨a, b, -, -, rfl⟩
  exact ⟨(a, b), rfl⟩

/-- S000052 has P000060. -/
@[pibase_trait]
theorem stronglyConnectedSpace : StronglyConnectedSpace Golomb := by
  refine ⟨fun f x y ↦ ?_⟩
  by_contra hne
  set ε := |f x - f y| / 3
  have hε : 0 < ε := div_pos (abs_pos.2 (sub_ne_zero.2 hne)) (by norm_num)
  have hU : IsOpen {z | |f z - f x| < ε} :=
    isOpen_lt ((f.continuous.sub continuous_const).abs) continuous_const
  have hV : IsOpen {z | |f z - f y| < ε} :=
    isOpen_lt ((f.continuous.sub continuous_const).abs) continuous_const
  obtain ⟨c, hc, hcw⟩ := exists_mem_closure_inter hU hV ⟨x, by simpa using hε⟩
    ⟨y, by simpa using hε⟩
  obtain ⟨h1, h2⟩ := hcw (mk c hc) (by simp)
  have hcl : ∀ t, closure {z | |f z - f t| < ε} ⊆ {z | |f z - f t| ≤ ε} := fun t ↦
    closure_minimal (fun z (hz : |f z - f t| < ε) ↦ show |f z - f t| ≤ ε from hz.le)
      (isClosed_le ((f.continuous.sub continuous_const).abs) continuous_const)
  have e1 := hcl x h1
  have e2 := hcl y h2
  simp only [Set.mem_ofPred_eq] at e1 e2
  have h3 : 3 * ε = |f x - f y| := by simp only [ε]; ring
  have : |f x - f y| ≤ |f (mk c hc) - f x| + |f (mk c hc) - f y| := by
    rw [abs_sub_comm (f (mk c hc)) (f x)]; exact abs_sub_le _ _ _
  linarith

/-- S000052 has P000181. -/
@[pibase_trait]
theorem countablyInfinite : CountablyInfinite Golomb where
  toCountable := Countable.of_equiv _ (WithTopology.equiv _ _).symm
  toInfinite := Infinite.of_injective (fun n : ℕ ↦ mk (n + 1) (by omega)) fun m n h ↦ by
    simpa using congrArg v h

/-- Multiplication by `2`. -/
def double : C(Golomb, Golomb) where
  toFun x := mk (2 * v x) (by have := one_le_v x; omega)
  continuous_toFun := continuous_of_modEq _ (fun x ↦ by simp)
    fun x y d h ↦ by simpa using Nat.ModEq.mul_left 2 h

/-- S000052 has P000089 false. -/
@[pibase_trait]
theorem not_fixedPointProperty : ¬FixedPointProperty Golomb := by
  intro h
  obtain ⟨x, hx⟩ := h.exists_fixed double
  have := congrArg v hx
  simp only [double, ContinuousMap.coe_mk, v_mk] at this
  have := one_le_v x
  omega

/-- S000052 has P000204 false. -/
@[pibase_trait]
theorem not_hasCutPoint : ¬HasCutPoint Golomb := by
  intro h
  obtain ⟨p, hp⟩ := h.exists_cutPoint
  apply hp
  have : T2Space Golomb := t2Space
  have hs : IsOpen ({p}ᶜ : Set Golomb) := isClosed_singleton.isOpen_compl
  intro u w hu hw hsub ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨c, hc, hcw⟩ := exists_mem_closure_inter (hs.inter hu) (hs.inter hw) ⟨x, hx⟩ ⟨y, hy⟩
  have hk : 1 ≤ c * (v p + 1) := Nat.mul_pos hc (by omega)
  obtain ⟨h1, h2⟩ := hcw (mk _ hk) (by simp)
  have hne : mk _ hk ≠ p := fun h ↦ by
    have := congrArg v h
    simp only [v_mk] at this
    have : v p + 1 ≤ c * (v p + 1) := Nat.le_mul_of_pos_left _ hc
    omega
  rcases hsub hne with hz | hz
  · obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 h2 u hu hz
    exact ⟨z, hz2.1, hz1, hz2.2⟩
  · obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 h1 w hw hz
    exact ⟨z, hz2.1, hz2.2, hz1⟩

/-- The value of the self-map `selfMap A` on `n`. -/
def F (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) : ℕ :=
  n + ∑ k ∈ Finset.range n, if k ∈ A then n.descFactorial (k + 1) else 0

theorem F_eq_sum (A : Set ℕ) [DecidablePred (· ∈ A)] {n N : ℕ} (h : n ≤ N) :
    F A n = n + ∑ k ∈ Finset.range N, if k ∈ A then n.descFactorial (k + 1) else 0 := by
  rw [F, Finset.sum_subset (Finset.range_subset_range.2 h)]
  intro k _ hk
  simp only [Finset.mem_range, not_lt] at hk
  split_ifs
  · exact Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
  · rfl

theorem cast_descFactorial_succ (n k : ℕ) :
    ((n.descFactorial (k + 1) : ℕ) : ℤ) = ((n : ℤ) - k) * n.descFactorial k := by
  rw [Nat.descFactorial_succ]
  rcases le_or_gt k n with h | h
  · push_cast [Nat.cast_sub h]; ring
  · simp [Nat.descFactorial_eq_zero_iff_lt.2 h]

theorem sub_dvd_descFactorial (x y k : ℕ) :
    ((y : ℤ) - x) ∣ (y.descFactorial k : ℤ) - x.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [cast_descFactorial_succ, cast_descFactorial_succ]
    have : ((y : ℤ) - k) * y.descFactorial k - ((x : ℤ) - k) * x.descFactorial k =
        ((y : ℤ) - k) * ((y.descFactorial k : ℤ) - x.descFactorial k) +
          ((y : ℤ) - x) * x.descFactorial k := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)

theorem sub_dvd_F (A : Set ℕ) [DecidablePred (· ∈ A)] (x y : ℕ) :
    ((y : ℤ) - x) ∣ (F A y : ℤ) - F A x := by
  rw [F_eq_sum A (le_max_left y x), F_eq_sum A (le_max_right y x)]
  push_cast
  have : ((y : ℤ) + ∑ k ∈ Finset.range (max y x),
        ((if k ∈ A then (y.descFactorial (k + 1) : ℤ) else 0))) -
      ((x : ℤ) + ∑ k ∈ Finset.range (max y x),
        ((if k ∈ A then (x.descFactorial (k + 1) : ℤ) else 0))) =
      ((y : ℤ) - x) + ∑ k ∈ Finset.range (max y x), ((if k ∈ A then
        ((y.descFactorial (k + 1) : ℤ) - x.descFactorial (k + 1)) else 0)) := by
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  rw [this]
  refine dvd_add dvd_rfl (Finset.dvd_sum fun k _ ↦ ?_)
  split_ifs
  · exact sub_dvd_descFactorial x y _
  · exact dvd_zero _

theorem dvd_F (A : Set ℕ) [DecidablePred (· ∈ A)] {n : ℕ} (hn : 1 ≤ n) : n ∣ F A n := by
  refine dvd_add dvd_rfl (Finset.dvd_sum fun k _ ↦ ?_)
  split_ifs
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.succ_descFactorial_succ]
    exact dvd_mul_right _ _
  · exact dvd_zero _

/-- A continuous self-map of the Golomb space attached to a set of naturals. -/
noncomputable def selfMap (A : Set ℕ) : C(Golomb, Golomb) := by
  classical
  exact
  { toFun x := mk (F A (v x)) (le_trans (one_le_v x) (Nat.le_add_right _ _))
    continuous_toFun := continuous_of_modEq _ (fun x ↦ by simpa using dvd_F A (one_le_v x))
      fun x y d h ↦ by
        simp only [v_mk]
        rw [Nat.modEq_iff_dvd] at h ⊢
        exact h.trans (sub_dvd_F A _ _) }

theorem selfMap_injective : Function.Injective selfMap := by
  classical
  intro A B hAB
  by_contra hne
  have hex : ∃ k, ¬(k ∈ A ↔ k ∈ B) := by
    by_contra h
    push Not at h
    exact hne (Set.ext fun k ↦ by simpa using h k)
  let k := Nat.find hex
  have hk : ¬(k ∈ A ↔ k ∈ B) := Nat.find_spec hex
  have hlt : ∀ j < k, (j ∈ A ↔ j ∈ B) := fun j hj ↦ by
    by_contra h; exact Nat.find_min hex hj h
  have h1 := congrArg v (DFunLike.congr_fun hAB (mk (k + 1) (by omega)))
  simp only [selfMap, ContinuousMap.coe_mk, v_mk, F] at h1
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at h1
  have hsum : (∑ j ∈ Finset.range k, if j ∈ A then (k + 1).descFactorial (j + 1) else 0) =
      ∑ j ∈ Finset.range k, if j ∈ B then (k + 1).descFactorial (j + 1) else 0 :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [if_congr (hlt j (Finset.mem_range.1 hj)) rfl rfl]
  rw [hsum] at h1
  have hpos : 0 < (k + 1).descFactorial (k + 1) := by
    rw [Nat.descFactorial_self]; exact Nat.factorial_pos _
  by_cases hA : k ∈ A <;> by_cases hB : k ∈ B
  · exact hk ⟨fun _ ↦ hB, fun _ ↦ hA⟩
  · simp only [hA, hB, ↓reduceIte] at h1; omega
  · simp only [hA, hB, ↓reduceIte] at h1; omega
  · exact hk ⟨fun h ↦ absurd h hA, fun h ↦ absurd h hB⟩

/-- S000052 has P000138 false. -/
@[pibase_trait]
theorem not_countablyManySelfMaps : ¬CountablyManySelfMaps Golomb := by
  intro h
  have := h.countable
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (C(Golomb, Golomb))
  exact Function.cantor_injective _ (he.comp selfMap_injective)

/-- S000052 has P000041 false. -/
@[pibase_trait]
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace Golomb := by
  intro h
  let x := mk 1 le_rfl
  have hs : G 2 1 ∈ 𝓝 x := (isOpen_G two_pos (Nat.coprime_one_right _)).mem_nhds
    (Nat.ModEq.refl _)
  obtain ⟨C, ⟨hCo, hxC, hCc⟩, hCs⟩ := (h.open_connected_basis x).mem_iff.1 hs
  obtain ⟨m, hm, -, hmC⟩ := isOpen_iff.1 hCo x hxC
  have hy1 : 1 ≤ 1 + m := by omega
  let y := mk (1 + m) hy1
  have hyC : y ∈ C := hmC (show 1 + m ≡ 1 [MOD m] by simp [Nat.ModEq])
  let q := 2 ^ (m + 1)
  have hq : 1 + m < q := by
    show 1 + m < 2 ^ (m + 1)
    have := @Nat.lt_two_pow_self m
    have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega
  have hodd : ∀ z ∈ C, Odd (v z) := fun z hz ↦ by
    have := hCs hz
    rw [mem_G, Nat.ModEq] at this
    exact Nat.odd_iff.2 this
  let W : Set Golomb := {z | Odd (v z) ∧ ¬v z ≡ 1 [MOD q]}
  have hW : IsOpen W := isOpen_iff.2 fun z ⟨hz1, hz2⟩ ↦ by
    refine ⟨q, by positivity, Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hz1), ?_⟩
    intro w hw
    refine ⟨?_, fun h ↦ hz2 (hw.symm.trans h)⟩
    have h2 : v w ≡ v z [MOD 2] := Nat.ModEq.of_dvd (dvd_pow_self 2 (by omega)) hw
    rw [Nat.odd_iff] at hz1 ⊢
    exact Eq.trans h2 hz1
  obtain ⟨z, -, hzU, hzW⟩ := hCc.isPreconnected (G q 1) W
    (isOpen_G (by positivity) (Nat.coprime_one_right _)) hW
    (fun z hz ↦ by
      by_cases h : v z ≡ 1 [MOD q]
      · exact Or.inl h
      · exact Or.inr ⟨hodd z hz, h⟩)
    ⟨x, hxC, Nat.ModEq.refl _⟩
    ⟨y, hyC, hodd y hyC, fun h ↦ by
      simp only [y, v_mk, Nat.ModEq] at h
      rw [Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt (by omega)] at h
      omega⟩
  exact hzW.2 hzU

theorem exists_prime_pow {a b n : ℕ} (ha : Odd a ∨ 4 ∣ a) (h : ¬n ≡ b [MOD a]) :
    ∃ p e, p.Prime ∧ 1 ≤ e ∧ 3 ≤ p ^ e ∧ p ^ e ∣ a ∧ ¬n ≡ b [MOD p ^ e] := by
  have hmod : ∀ q, n ≡ b [MOD q] ↔ q ∣ ((b : ℤ) - n).natAbs := fun q ↦ by
    rw [Nat.modEq_iff_dvd, Int.natCast_dvd]
  rw [hmod, Nat.dvd_iff_prime_pow_dvd_dvd] at h
  push Not at h
  obtain ⟨p, k, hp, hka, hkN⟩ := h
  have hk0 : k ≠ 0 := by rintro rfl; simp at hkN
  have hle : p ≤ p ^ k := Nat.le_self_pow hk0 p
  have hp2 := hp.two_le
  by_cases h3 : 3 ≤ p ^ k
  · exact ⟨p, k, hp, by omega, h3, hka, by rwa [hmod]⟩
  · have hpk : p ^ k = 2 := by omega
    have hp' : p = 2 := by omega
    rw [hpk] at hka hkN
    have h4 : 4 ∣ a := ha.resolve_left fun ho ↦ by
      rw [Nat.odd_iff] at ho; omega
    refine ⟨2, 2, Nat.prime_two, by norm_num, by norm_num, by simpa using h4, ?_⟩
    rw [hmod]
    exact fun h ↦ hkN (dvd_trans (by norm_num) h)

theorem coprime_prime_pow {p e n : ℕ} (hp : p.Prime) (hn : ¬p ∣ n) : Nat.Coprime (p ^ e) n :=
  Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 hn)

theorem interior_closure_G {a b : ℕ} (ha : Odd a ∨ 4 ∣ a) :
    interior (closure (G a b)) ⊆ G a b := by
  intro x hx
  by_contra hxb
  obtain ⟨p, e, hp, he, h3, hpa, hpx⟩ := exists_prime_pow ha hxb
  have hq0 : 0 < p ^ e := by positivity
  by_cases hpv : p ∣ v x
  · obtain ⟨m, hm, hmc, hsub⟩ := mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
    have hpm : ¬p ∣ m := fun h ↦ hp.one_lt.ne' (Nat.dvd_one.1
      (hmc ▸ Nat.dvd_gcd h hpv))
    let r := if b % p ^ e = 1 then p ^ e - 1 else 1
    have hr : r < p ^ e := by simp only [r]; split_ifs <;> omega
    have hpr : ¬p ∣ r := by
      simp only [r]
      split_ifs
      · intro h
        have h1 : p ∣ p ^ e := dvd_pow_self p (by omega)
        have : p ∣ p ^ e - (p ^ e - 1) := Nat.dvd_sub h1 h
        rw [show p ^ e - (p ^ e - 1) = 1 by omega] at this
        exact hp.one_lt.ne' (Nat.dvd_one.1 this)
      · exact fun h ↦ hp.one_lt.ne' (Nat.dvd_one.1 h)
    have hgcd : Nat.gcd m (p ^ e) = 1 := Nat.Coprime.symm (coprime_prime_pow hp hpm)
    obtain ⟨z, hz1, hzm, hzq⟩ := exists_crt (r := v x) (s := r) hm hq0 
      (by rw [hgcd]; exact Nat.modEq_one)
    have hzcl : mk z hz1 ∈ closure (G a b) := hsub hzm
    have hpz : ¬p ∣ z := fun h ↦ hpr ((hzq.dvd_iff (dvd_pow_self p (by omega))).1 h)
    have := modEq_of_mem_closure hzcl hpa hq0 (coprime_prime_pow hp hpz)
    simp only [v_mk] at this
    have hrb := hzq.symm.trans this
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr] at hrb
    simp only [r] at hrb
    split_ifs at hrb with hb <;> omega
  · exact hpx (modEq_of_mem_closure (interior_subset hx) hpa hq0 (coprime_prime_pow hp hpv))

/-- S000052 has P000010. -/
@[pibase_trait]
theorem semiregularSpace : SemiregularSpace Golomb := by
  refine ⟨{s | ∃ a b, 0 < a ∧ Nat.Coprime a b ∧ (Odd a ∨ 4 ∣ a) ∧ s = G a b},
    isTopologicalBasis_of_isOpen_of_nhds ?_ ?_, ?_⟩
  · rintro _ ⟨a, b, ha, hab, -, rfl⟩; exact isOpen_G ha hab
  · intro x u hx hu
    obtain ⟨a, ha, hc, hsub⟩ := isOpen_iff.1 hu x hx
    rcases Nat.even_or_odd a with hae | hao
    · have hxo : Odd (v x) := by
        rcases Nat.even_or_odd (v x) with h | h
        · exact absurd (Nat.dvd_gcd (even_iff_two_dvd.1 hae) (even_iff_two_dvd.1 h))
            (by rw [hc]; norm_num)
        · exact h
      have h4 : Nat.Coprime 4 (v x) :=
        (Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 hxo) : Nat.Coprime (2 ^ 2) _)
      exact ⟨G (4 * a) (v x), ⟨4 * a, v x, by omega, Nat.coprime_mul_iff_left.2 ⟨h4, hc⟩,
        Or.inr (dvd_mul_right 4 a), rfl⟩, Nat.ModEq.refl _,
        fun z hz ↦ hsub (Nat.ModEq.of_mul_left 4 hz)⟩
    · exact ⟨G a (v x), ⟨a, v x, ha, hc, Or.inl hao, rfl⟩, Nat.ModEq.refl _, hsub⟩
  · rintro _ ⟨a, b, ha, hab, hodd, rfl⟩
    exact (interior_closure_G hodd).antisymm
      (interior_maximal subset_closure (isOpen_G ha hab))

/-- S000052 has P000082 false: no neighborhood of `1` is regular. -/
@[pibase_trait]
theorem not_locallyMetrizableSpace : ¬LocallyMetrizableSpace Golomb := by
  intro h
  let x0 := mk 1 le_rfl
  obtain ⟨U, hU, hmet⟩ := h.exists_nhds x0
  have : RegularSpace U := inferInstance
  obtain ⟨a, ha, -, haU⟩ := mem_nhds_iff.1 hU
  obtain ⟨r, hr1, hr⟩ := Nat.exists_infinite_primes (a + 1)
  have hra : ¬r ∣ a := Nat.not_dvd_of_pos_of_lt ha (by omega)
  let y0 : U := ⟨x0, mem_of_mem_nhds hU⟩
  have hV : Subtype.val ⁻¹' G (a * r) 1 ∈ 𝓝 y0 :=
    ((isOpen_G (Nat.mul_pos ha hr.pos) (Nat.coprime_one_right _)).preimage
      continuous_subtypeVal).mem_nhds (Nat.ModEq.refl _)
  obtain ⟨S, ⟨hS, hSc⟩, hSV⟩ := (closed_nhds_basis y0).mem_iff.1 hV
  obtain ⟨u, hu, huS⟩ := (mem_nhds_subtype _ _ _).1 hS
  obtain ⟨m, hm, -, hmu⟩ := mem_nhds_iff.1 hu
  obtain ⟨t, ht, rfl⟩ := isClosed_induced_iff.1 hSc
  set m' := a * m * r
  have hm' : 0 < m' := Nat.mul_pos (Nat.mul_pos ha hm) hr.pos
  obtain ⟨e, g, hrg, hm'eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm'.ne' r hr.one_lt.ne'
  have he : e ≠ 0 := by
    rintro rfl
    simp only [pow_zero, one_mul] at hm'eq
    exact hrg (hm'eq ▸ dvd_mul_left r (a * m))
  have hg0 : 0 < g := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hm'eq; omega
  have hcop : Nat.Coprime (r ^ e) g := coprime_prime_pow hr hrg
  obtain ⟨y, hy1, hyg, hyr⟩ := exists_crt (r := 1) (s := 0) hg0 (pow_pos hr.pos e)
    (by rw [Nat.Coprime.gcd_eq_one hcop.symm]; exact Nat.modEq_one)
  have hry : r ^ e ∣ y := Nat.modEq_zero_iff_dvd.1 hyr
  have hag : a ∣ g := (coprime_prime_pow hr hra (e := e)).symm.dvd_of_dvd_mul_left
    (hm'eq ▸ (dvd_mul_right a m).trans (dvd_mul_right _ r))
  have hyU : mk y hy1 ∈ U := haU (Nat.ModEq.of_dvd hag hyg)
  have hycl : mk y hy1 ∈ closure (G m' 1) := by
    refine mem_closure_G (g := g) hm' hyg fun k hk ↦ ?_
    have hk' : Nat.Coprime k (r ^ e) := Nat.Coprime.coprime_dvd_right hry hk
    rw [hm'eq, Nat.Coprime.gcd_mul_left_cancel_right]
    · exact Nat.gcd_dvd_right _ _
    · exact hk'.symm
  have hsub : G m' 1 ⊆ t := fun z hz ↦ by
    have hzU : z ∈ U := haU (Nat.ModEq.of_mul_right m (Nat.ModEq.of_mul_right r hz))
    exact huS (a := ⟨z, hzU⟩) (hmu (Nat.ModEq.of_mul_left a (Nat.ModEq.of_mul_right r hz)))
  have hyt : mk y hy1 ∈ t := closure_minimal hsub ht hycl
  have hyV := hSV (a := ⟨mk y hy1, hyU⟩) hyt
  have h1 : y ≡ 1 [MOD r] := Nat.ModEq.of_mul_left a hyV
  have : r ∣ 1 := (h1.dvd_iff dvd_rfl).1 ((dvd_pow_self r he).trans hry)
  exact hr.one_lt.ne' (Nat.dvd_one.1 this)

/-- The closure of a nonempty open set contains every point divisible by all prime factors of
some number. -/
theorem exists_primeFactors_mem_closure {U : Set Golomb} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ a, 0 < a ∧ ∀ w, (∀ p, p.Prime → p ∣ a → p ∣ v w) → w ∈ closure U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨a, ha, -, hsub⟩ := isOpen_iff.1 hU x hx
  refine ⟨a, ha, fun w hw ↦ closure_mono hsub (mem_closure_G (g := 1) ha Nat.modEq_one
    fun k hk ↦ ?_)⟩
  rw [Nat.Coprime.gcd_eq_one (Nat.coprime_of_dvd fun p hp hpk hpa ↦
    (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.Coprime.coprime_dvd_left hpk hk) (hw p hp hpa))]

/-- Neighborhoods of `1` and `z` whose closures meet only in multiples of all prime factors
of `M`. -/
theorem closure_inter_subset {M z : ℕ} (hz : 2 ≤ z) {w : Golomb}
    (hw1 : w ∈ closure (G (M ^ z) 1)) (hwz : w ∈ closure (G (M ^ z) z)) :
    ∀ p, p.Prime → p ∣ M → p ∣ v w := by
  intro p hp hpM
  by_contra hpw
  have hq : p ^ z ∣ M ^ z := pow_dvd_pow_of_dvd hpM z
  have hq0 : 0 < p ^ z := pow_pos hp.pos z
  have h1 := modEq_of_mem_closure hw1 hq hq0 (coprime_prime_pow hp hpw)
  have h2 := modEq_of_mem_closure hwz hq hq0 (coprime_prime_pow hp hpw)
  have h3 := (Nat.modEq_iff_dvd' (by omega)).1 (h1.symm.trans h2)
  have h4 := Nat.le_of_dvd (by omega) h3
  have h5 : z < p ^ z := Nat.lt_pow_self hp.one_lt
  omega

/-- If `p ∣ x`, the closures of any neighborhoods of `x` and `y` meet outside `pℕ`. -/
theorem exists_not_dvd_mem_closure {p : ℕ} (hp : p.Prime) {x y : Golomb} (hpx : p ∣ v x)
    {Ux Uy : Set Golomb} (hUx : Ux ∈ 𝓝 x) (hUy : Uy ∈ 𝓝 y) :
    ∃ w ∈ closure Ux ∩ closure Uy, ¬p ∣ v w := by
  obtain ⟨b, hb, hbx, hbU⟩ := mem_nhds_iff.1 hUx
  obtain ⟨d, hd, hdy, hdU⟩ := mem_nhds_iff.1 hUy
  have hpb : ¬p ∣ b := fun h ↦ hp.one_lt.ne' (Nat.dvd_one.1 (hbx ▸ Nat.dvd_gcd h hpx))
  obtain ⟨e, d', hpd', hdeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' p hp.one_lt.ne'
  have hd'0 : 0 < d' := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hdeq; omega
  let c := b * d'
  have hpc : ¬p ∣ c := fun h ↦ (Nat.Prime.dvd_mul hp).1 h |>.elim hpb hpd'
  let ρ := if p ∣ v y then 1 else v y
  have hpρ : ¬p ∣ ρ := by
    simp only [ρ]; split_ifs with h
    · exact fun h' ↦ hp.one_lt.ne' (Nat.dvd_one.1 h')
    · exact h
  have hcop : Nat.Coprime (p ^ (e + 1)) c := coprime_prime_pow hp hpc
  obtain ⟨w, hw1, hwp, hwc⟩ := exists_crt (r := ρ) (s := 0) (pow_pos hp.pos (e + 1))
    (Nat.mul_pos hb hd'0) (by rw [Nat.Coprime.gcd_eq_one hcop]; exact Nat.modEq_one)
  have hcw : c ∣ w := Nat.modEq_zero_iff_dvd.1 hwc
  refine ⟨mk w hw1, ⟨closure_mono hbU (mem_closure_G (g := 1) hb Nat.modEq_one fun k hk ↦ ?_),
    closure_mono hdU (mem_closure_G (g := p ^ e) hd ?_ fun k hk ↦ ?_)⟩, ?_⟩
  · rw [Nat.Coprime.gcd_eq_one (Nat.Coprime.coprime_dvd_right
      ((dvd_mul_right b d').trans hcw) hk)]
  · simp only [v_mk]
    rcases Nat.eq_zero_or_pos e with he | he
    · simp [he, Nat.modEq_one]
    · have hpd : p ∣ d := hdeq ▸ (dvd_pow_self p he.ne').trans (dvd_mul_right _ _)
      have hpy : ¬p ∣ v y := fun h ↦ hp.one_lt.ne' (Nat.dvd_one.1 (hdy ▸ Nat.dvd_gcd hpd h))
      have : ρ = v y := by simp [ρ, hpy]
      rw [this] at hwp
      exact Nat.ModEq.of_dvd (pow_dvd_pow p (Nat.le_succ e)) hwp
  · have hk' : Nat.Coprime d' k := (Nat.Coprime.coprime_dvd_right
      ((dvd_mul_left d' b).trans hcw) hk).symm
    rw [hdeq, Nat.Coprime.gcd_mul_right_cancel_right _ hk']
    exact Nat.gcd_dvd_right _ _
  · simp only [v_mk]
    exact fun h ↦ hpρ ((hwp.dvd_iff (dvd_pow_self p (Nat.succ_ne_zero e))).1 h)

/-- S000052 has P000086 false: no homeomorphism maps `1` to `2`. -/
@[pibase_trait]
theorem not_homogeneousSpace : ¬HomogeneousSpace Golomb := by
  intro h
  obtain ⟨φ, hφ⟩ := h.exists_homeomorph (mk 1 le_rfl) (mk 2 (by norm_num))
  let P : Set Golomb := {w | 2 ∣ v w}
  have hP : closure (G (2 ^ 3) 1) ∩ closure (G (2 ^ 3) 3) ⊆ P := fun w ⟨h1, h2⟩ ↦
    closure_inter_subset (by norm_num) h1 h2 2 Nat.prime_two dvd_rfl
  have hopen : ∀ b, Nat.Coprime (2 ^ 3) b → IsOpen (φ ⁻¹' G (2 ^ 3) b) := fun b hb ↦
    (isOpen_G (by norm_num) hb).preimage φ.continuous
  obtain ⟨a1, ha1, h1⟩ := exists_primeFactors_mem_closure (hopen 1 (by norm_num))
    ⟨φ.symm (mk 1 le_rfl), by simp [mem_G, Nat.ModEq.refl]⟩
  obtain ⟨a2, ha2, h2⟩ := exists_primeFactors_mem_closure (hopen 3 (by norm_num))
    ⟨φ.symm (mk 3 (by norm_num)), by simp [mem_G, Nat.ModEq.refl]⟩
  set M := a1 * a2
  have hRM : ∀ w, (∀ p, p.Prime → p ∣ M → p ∣ v w) → 2 ∣ v (φ w) := fun w hw ↦ by
    have hw1 := h1 w fun p hp hpa ↦ hw p hp (hpa.trans (dvd_mul_right _ _))
    have hw2 := h2 w fun p hp hpa ↦ hw p hp (hpa.trans (dvd_mul_left _ _))
    rw [← φ.preimage_closure] at hw1 hw2
    exact hP ⟨hw1, hw2⟩
  have hM : 0 < M := Nat.mul_pos ha1 ha2
  set z := M + 1
  have hMz : Nat.Coprime M z := by simp [z]
  have hcz : Nat.Coprime (M ^ z) z := Nat.Coprime.pow_left _ hMz
  let Ux := G (M ^ z) 1
  let Uz := G (M ^ z) z
  have hUx : IsOpen Ux := isOpen_G (pow_pos hM _) (Nat.coprime_one_right _)
  have hUz : IsOpen Uz := isOpen_G (pow_pos hM _) hcz
  obtain ⟨w, ⟨hw1, hw2⟩, hw⟩ := exists_not_dvd_mem_closure Nat.prime_two
    (x := mk 2 (by norm_num)) (y := φ (mk z (by omega))) (by simp)
    ((φ.isOpenMap _ hUx).mem_nhds ⟨mk 1 le_rfl, Nat.ModEq.refl _, hφ⟩)
    ((φ.isOpenMap _ hUz).mem_nhds ⟨mk z (by omega), Nat.ModEq.refl _, rfl⟩)
  rw [← φ.image_closure] at hw1 hw2
  obtain ⟨w1, hw1', rfl⟩ := hw1
  obtain ⟨w2, hw2', hw2eq⟩ := hw2
  obtain rfl := φ.injective hw2eq.symm
  exact hw (hRM w1 (closure_inter_subset (by omega) hw1' hw2'))

/-- A criterion for a subset of the Golomb space to be preconnected. -/
theorem isPreconnected_of_closure {S : Set Golomb}
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ a c, 0 < a → Nat.Coprime a (v x) → 0 < c → Nat.Coprime c (v y) →
      ∃ w ∈ S, w ∈ closure (G a (v x) ∩ S) ∧ w ∈ closure (G c (v y) ∩ S)) :
    IsPreconnected S := by
  intro u w hu hw hsub ⟨x, hxS, hxu⟩ ⟨y, hyS, hyw⟩
  obtain ⟨a, ha, hax, hau⟩ := isOpen_iff.1 hu x hxu
  obtain ⟨c, hc, hcy, hcw⟩ := isOpen_iff.1 hw y hyw
  obtain ⟨z, hzS, hz1, hz2⟩ := h x hxS y hyS a c ha hax hc hcy
  rcases hsub hzS with hzu | hzw
  · obtain ⟨t, htu, htc, htS⟩ := mem_closure_iff.1 hz2 u hu hzu
    exact ⟨t, htS, htu, hcw htc⟩
  · obtain ⟨t, htw, hta, htS⟩ := mem_closure_iff.1 hz1 w hw hzw
    exact ⟨t, htS, hau hta, htw⟩

theorem odd_of_coprime {a n : ℕ} (h : Nat.Coprime a n) (hn : 2 ∣ n) : Odd a := by
  rcases Nat.even_or_odd a with ha | ha
  · exact absurd (Nat.dvd_gcd (even_iff_two_dvd.1 ha) hn) (by rw [h]; norm_num)
  · exact ha

/-- S000052 has P000044 false: the space is the union of the connected sets
`{x ≡ 2 mod 4}` and `{x ≢ 2 mod 4}`. -/
@[pibase_trait]
theorem not_biconnectedSpace : ¬BiconnectedSpace Golomb := by
  intro h
  let A : Set Golomb := {z | v z % 4 = 2}
  have hA : IsPreconnected A := by
    refine isPreconnected_of_closure fun x hx y hy a c ha hax hc hcy ↦ ?_
    have hx2 : 2 ∣ v x := by simp only [A, Set.mem_ofPred_eq] at hx; omega
    have hy2 : 2 ∣ v y := by simp only [A, Set.mem_ofPred_eq] at hy; omega
    obtain ⟨a', rfl⟩ := odd_of_coprime hax hx2
    obtain ⟨c', rfl⟩ := odd_of_coprime hcy hy2
    have hw1 : 1 ≤ 2 * (2 * a' + 1) * (2 * c' + 1) := Nat.succ_le_of_lt (by positivity)
    have hw4 : (2 * (2 * a' + 1) * (2 * c' + 1)) % 4 = 2 := by
      have : (2 * (2 * a' + 1) * (2 * c' + 1)) = 4 * (2 * a' * c' + a' + c') + 2 := by ring
      omega
    have hcl : ∀ (t : Golomb) (e : ℕ), t ∈ A → (2 * e + 1) ∣ (2 * a' + 1) * (2 * c' + 1) →
        mk _ hw1 ∈ closure (G (2 * e + 1) (v t) ∩ A) := fun t e ht he ↦ by
      have hsub : G (4 * (2 * e + 1)) (v t) ⊆ G (2 * e + 1) (v t) ∩ A := fun z hz ↦
        ⟨Nat.ModEq.of_mul_left 4 hz, by
          have := Nat.ModEq.of_mul_right _ hz
          simp only [A, Set.mem_ofPred_eq] at ht ⊢
          rw [Nat.ModEq] at this; omega⟩
      refine closure_mono hsub (mem_closure_G (g := 4) (by omega) ?_ fun k hk ↦ ?_)
      · simp only [A, Set.mem_ofPred_eq] at ht
        simp only [v_mk, Nat.ModEq]; omega
      · have hke : Nat.Coprime (2 * e + 1) k := (Nat.Coprime.coprime_dvd_right
          (he.trans (by simp only [v_mk, mul_assoc]; exact dvd_mul_left _ _)) hk).symm
        rw [Nat.Coprime.gcd_mul_right_cancel_right _ hke]
        exact Nat.gcd_dvd_right _ _
    exact ⟨mk _ hw1, by simpa [A] using hw4, hcl x a' hx (dvd_mul_right _ _),
      hcl y c' hy (dvd_mul_left _ _)⟩
  have hB : IsPreconnected Aᶜ := by
    refine isPreconnected_of_closure fun x hx y hy a c ha hax hc hcy ↦ ?_
    have hw1 : 1 ≤ 4 * a * c := Nat.mul_pos (Nat.mul_pos (by norm_num) ha) hc
    have hcl : ∀ (t : Golomb) (e : ℕ), 0 < e → t ∈ Aᶜ → e ∣ a * c →
        mk _ hw1 ∈ closure (G e (v t) ∩ Aᶜ) := fun t e he ht hec ↦ by
      have hsub : G (4 * e) (v t) ⊆ G e (v t) ∩ Aᶜ := fun z hz ↦
        ⟨Nat.ModEq.of_mul_left 4 hz, by
          have := Nat.ModEq.of_mul_right _ hz
          simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq] at ht ⊢
          rw [Nat.ModEq] at this; omega⟩
      refine closure_mono hsub (mem_closure_G_of_dvd (by omega) ?_)
      simp only [v_mk, mul_assoc]
      exact Nat.mul_dvd_mul_left 4 hec
    refine ⟨mk _ hw1, ?_, hcl x a ha hx (dvd_mul_right _ _), hcl y c hc hy (dvd_mul_left _ _)⟩
    simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, v_mk, mul_assoc, Nat.mul_mod_right]
    omega
  refine h.not_partition A Aᶜ disjoint_compl_right (union_compl_self A) hA hB
    ⟨mk 2 (by norm_num), by simp [A], mk 6 (by norm_num), by simp [A],
      fun h ↦ by simpa using congrArg v h⟩
    ⟨mk 1 le_rfl, by simp [A], mk 3 (by norm_num), by simp [A],
      fun h ↦ by simpa using congrArg v h⟩

end PiBase.Golomb
