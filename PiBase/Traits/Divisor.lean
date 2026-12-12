module

public import Mathlib
public import PiBase.Meta
public import PiBase.Lemmas.Specializes
public import PiBase.Properties.ArtinianSpace
public import PiBase.Properties.CountablyInfinite
public import PiBase.Properties.LocallyFiniteSpace
public import PiBase.Properties.FixedPointProperty
public import PiBase.Properties.UltraconnectedSpace
public import PiBase.Properties.SemiregularSpace
public import PiBase.Spaces.Divisor

/-!
# Traits of `Divisor` (S000049)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.Divisor

/-- The underlying natural number of a point. -/
def v (x : Divisor) : ℕ := x.ofTopology.val

lemma two_le_v (x : Divisor) : 2 ≤ v x := x.ofTopology.2

/-- The point of `Divisor` with value `n`. -/
def mk (n : ℕ) (h : 2 ≤ n) : Divisor := WithTopology.toTopology _ ⟨n, h⟩

@[simp] lemma v_mk (n : ℕ) (h : 2 ≤ n) : v (mk n h) = n := rfl

lemma v_injective : Function.Injective v := fun _ _ h ↦
  WithTopology.ofTopology_injective _ (Subtype.ext h)

lemma generateOpen_dvd {s : Set Divisor.Carrier}
    (hs : GenerateOpen {S | ∃ n : ℕ, 2 ≤ n ∧ S = {x : Divisor.Carrier | x.val ∣ n}} s) :
    ∀ x ∈ s, ∀ y : Divisor.Carrier, y.val ∣ x.val → y ∈ s := by
  induction hs with
  | basic s hs =>
    obtain ⟨n, -, rfl⟩ := hs
    exact fun x hx y hy ↦ hy.trans hx
  | univ => simp
  | inter s t _ _ hs ht => exact fun x hx y hy ↦ ⟨hs x hx.1 y hy, ht x hx.2 y hy⟩
  | sUnion S _ hS =>
    rintro x ⟨s, hsS, hxs⟩ y hy
    exact ⟨s, hsS, hS s hsS x hxs y hy⟩

/-- Open sets are the sets closed under taking divisors. -/
theorem isOpen_iff {U : Set Divisor} : IsOpen U ↔ ∀ x ∈ U, ∀ y, v y ∣ v x → y ∈ U := by
  constructor
  · intro h x hx y hy
    exact generateOpen_dvd ((WithTopology.isOpen_iff _).1 h) x.ofTopology hx y.ofTopology hy
  · intro h
    rw [WithTopology.isOpen_iff]
    have : WithTopology.toTopology _ ⁻¹' U =
        ⋃ x ∈ WithTopology.toTopology _ ⁻¹' U, {y : Divisor.Carrier | y.val ∣ x.val} := by
      ext y
      simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
      exact ⟨fun hy ↦ ⟨y, hy, dvd_rfl⟩, fun ⟨x, hx, hyx⟩ ↦ h _ hx _ hyx⟩
    rw [this]
    exact @isOpen_biUnion _ _ (generateFrom _) _ _ fun x _ ↦
      GenerateOpen.basic _ ⟨x.val, x.2, rfl⟩

lemma isOpen_dvd (n : ℕ) : IsOpen {y : Divisor | v y ∣ n} :=
  isOpen_iff.2 fun _ hx _ hy ↦ hy.trans hx

theorem specializes_iff {x y : Divisor} : x ⤳ y ↔ v x ∣ v y := by
  rw [specializes_iff_forall_open]
  exact ⟨fun h ↦ h _ (isOpen_dvd (v y)) dvd_rfl, fun h U hU hy ↦ isOpen_iff.1 hU y hy x h⟩

lemma isOpen_singleton_of_prime {p : ℕ} (hp : p.Prime) : IsOpen {mk p hp.two_le} := by
  refine isOpen_iff.2 fun x hx y hy ↦ ?_
  rw [mem_singleton_iff] at hx ⊢
  subst hx
  apply v_injective
  rcases hp.eq_one_or_self_of_dvd _ hy with h | h
  · have := two_le_v y; omega
  · simpa using h

instance : AlexandrovDiscrete Divisor :=
  ⟨fun _ hS ↦ isOpen_iff.2 fun x hx y hxy ↦ mem_sInter.2 fun s hs ↦
    isOpen_iff.1 (hS s hs) x (hx s hs) y hxy⟩

/-- Multiplication by `k ≥ 1` as a continuous map. -/
def mulMap (k : ℕ) (hk : 1 ≤ k) : C(Divisor, Divisor) where
  toFun x := mk (k * v x) (by nlinarith [two_le_v x])
  continuous_toFun := continuous_def.2 fun _ hU ↦ isOpen_iff.2 fun _ hx _ hy ↦
    isOpen_iff.1 hU _ hx _ (by simpa using mul_dvd_mul_left k hy)

/-- S000049 has P000001. -/
@[pibase_trait]
theorem t0Space : T0Space Divisor := by
  rw [t0Space_iff_inseparable]
  intro x y h
  rw [inseparable_iff_specializes_and, specializes_iff, specializes_iff] at h
  exact v_injective (Nat.dvd_antisymm h.1 h.2)

/-- S000049 has P000010 false. -/
@[pibase_trait]
theorem not_semiregularSpace : ¬SemiregularSpace Divisor := by
  rintro ⟨B, hB, hreg⟩
  obtain ⟨O, hO, h2O, hOsub⟩ :=
    hB.exists_subset_of_mem_open (mem_singleton _) (isOpen_singleton_of_prime Nat.prime_two)
  have hO2 : O = {mk 2 le_rfl} := Subset.antisymm hOsub (singleton_subset_iff.2 h2O)
  have h4 : mk 4 (by norm_num) ∈ interior (closure O) := by
    refine interior_maximal (fun y hy ↦ ?_) (isOpen_dvd 4) (by simp)
    rw [hO2, ← specializes_iff_mem_closure, specializes_iff, v_mk]
    have h2 := two_le_v y
    have h4 : v y ≤ 4 := Nat.le_of_dvd (by norm_num) hy
    simp only [mem_ofPred_eq] at hy
    interval_cases (v y) <;> simp_all
  rw [hreg O hO, hO2, mem_singleton_iff] at h4
  have := congrArg v h4
  simp at this

/-- S000049 has P000014 false. -/
@[pibase_trait]
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace Divisor := by
  intro h
  have key : ∀ a b : ℕ, (ha : 2 ≤ a) → (hb : 2 ≤ b) → ¬a ∣ b →
      Disjoint (closure {mk a ha}) {mk b hb} := fun a b ha hb hab ↦ by
    rw [disjoint_singleton_right, ← specializes_iff_mem_closure, specializes_iff]
    simpa using hab
  have := h.completely_normal (key 4 6 (by norm_num) (by norm_num) (by norm_num))
    (key 6 4 (by norm_num) (by norm_num) (by norm_num)).symm
  rw [nhdsSet_singleton, nhdsSet_singleton] at this
  have h4 : mk 2 le_rfl ⤳ mk 4 (by norm_num) := specializes_iff.2 (by simp)
  have h6 : mk 2 le_rfl ⤳ mk 6 (by norm_num) := specializes_iff.2 (by simp)
  have := this.mono h4 h6
  rw [disjoint_self] at this
  exact (nhds_neBot (x := mk 2 le_rfl)).ne this

/-- S000049 has P000039 false. -/
@[pibase_trait]
theorem not_preirreducibleSpace : ¬PreirreducibleSpace Divisor := by
  intro h
  obtain ⟨x, -, hx2, hx3⟩ := h.isPreirreducible_univ _ _
    (isOpen_singleton_of_prime Nat.prime_two) (isOpen_singleton_of_prime Nat.prime_three)
    ⟨_, trivial, rfl⟩ ⟨_, trivial, rfl⟩
  rw [mem_singleton_iff] at hx2 hx3
  have := congrArg v (hx2.symm.trans hx3)
  simp at this

/-- S000049 has P000040. -/
@[pibase_trait]
theorem ultraconnectedSpace : UltraconnectedSpace Divisor := by
  refine ⟨fun A B hA hB ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
  let c := mk (v a * v b) (by nlinarith [two_le_v a, two_le_v b])
  refine ⟨c, (specializes_iff.2 ?_).mem_closed hA ha, (specializes_iff.2 ?_).mem_closed hB hb⟩
  · simp [c]
  · simp [c]

/-- S000049 has P000089 false. -/
@[pibase_trait]
theorem not_fixedPointProperty : ¬FixedPointProperty Divisor := by
  intro h
  obtain ⟨x, hx⟩ := h.exists_fixed (mulMap 2 (by norm_num))
  have := congrArg v hx
  simp only [mulMap, ContinuousMap.coe_mk, v_mk] at this
  have := two_le_v x
  omega

/-- S000049 has P000094. -/
@[pibase_trait]
theorem locallyFiniteSpace : LocallyFiniteSpace Divisor := by
  refine ⟨fun x ↦ ⟨_, (isOpen_dvd (v x)).mem_nhds dvd_rfl, ?_⟩⟩
  refine ((finite_Iic (v x)).preimage v_injective.injOn).subset fun y hy ↦ ?_
  exact Nat.le_of_dvd (by have := two_le_v x; omega) hy

/-- S000049 has P000181. -/
@[pibase_trait]
theorem countablyInfinite : CountablyInfinite Divisor where
  toCountable := v_injective.countable
  toInfinite := Infinite.of_injective (fun n : ℕ ↦ mk (n + 2) (by omega)) fun m n h ↦ by
    simpa using congrArg v h

/-- S000049 has P000199. -/
@[pibase_trait]
theorem contractibleSpace : ContractibleSpace Divisor := by
  have : Nonempty Divisor := ⟨mk 2 le_rfl⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨mk 2 le_rfl, ?_⟩
  refine (ContinuousMap.homotopic_of_specializes (g := mulMap 2 (by norm_num)) fun x ↦ ?_).trans
    (ContinuousMap.homotopic_of_specializes fun x ↦ ?_).symm
  · exact specializes_iff.2 (by simp [mulMap])
  · exact specializes_iff.2 (by simp [mulMap])

/-- S000049 has P000226 false. -/
@[pibase_trait]
theorem not_artinianSpace : ¬ArtinianSpace Divisor := by
  intro h
  have hV : ∀ k : ℕ, IsOpen {x : Divisor | k ≤ (v x).minFac} := fun k ↦
    isOpen_iff.2 fun x hx y hy ↦ by
      have hy1 : v y ≠ 1 := by have := two_le_v y; omega
      exact hx.trans (Nat.minFac_le_of_dvd (Nat.minFac_prime hy1).two_le
        ((Nat.minFac_dvd _).trans hy))
  let V : ℕ → Opens Divisor := fun k ↦ ⟨_, hV k⟩
  obtain ⟨_, ⟨k, rfl⟩, hmin⟩ :=
    h.wellFoundedLT.has_min (range V) ⟨_, mem_range_self 0⟩
  obtain ⟨p, hkp, hp⟩ := Nat.exists_infinite_primes k
  refine hmin (V (p + 1)) (mem_range_self _) ((lt_iff_le_and_exists_mem_notMem).2 ⟨?_, ?_⟩)
  · exact fun x (hx : p + 1 ≤ _) ↦ show k ≤ _ by omega
  · refine ⟨mk p hp.two_le, show k ≤ _ by simpa [hp.minFac_eq] using hkp, ?_⟩
    show ¬(p + 1 ≤ _)
    simp [hp.minFac_eq]

end PiBase.Divisor
