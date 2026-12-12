module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.HasCutPoint
public import PiBase.Properties.CountablyInfinite
public import PiBase.Properties.CountablyManySelfMaps
public import PiBase.Properties.FixedPointProperty
public import PiBase.Properties.HomogeneousSpace
public import PiBase.Properties.StronglyConnectedSpace
public import PiBase.Properties.BiconnectedSpace
public import PiBase.Properties.SemiregularSpace
public import PiBase.Spaces.Kirch

/-!
# Traits of `Kirch` (S000053)

We first show that the sets `B P x = {y | y ≡ x mod p for all p ∈ P}`, where `P` is a finite set
of primes not dividing `x`, form a neighborhood base of `x`. Using the Chinese remainder theorem,
`z ∈ closure (B P x)` iff `z ≡ x mod p` for all `p ∈ P` not dividing `z`. Everything else follows
from these two facts.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.Kirch

/-! ### Basic API -/

/-- The positive integer represented by a point of `Kirch`. -/
def v (x : Kirch) : ℕ := x.ofTopology.val

theorem one_le_v (x : Kirch) : 1 ≤ v x := x.ofTopology.2

theorem v_injective : Function.Injective v := fun _ _ h ↦
  WithTopology.ofTopology_injective _ (Subtype.ext h)

/-- The point of `Kirch` corresponding to a positive integer. -/
def mk (n : ℕ) (hn : 1 ≤ n) : Kirch := WithTopology.toTopology _ ⟨n, hn⟩

@[simp] theorem v_mk (n : ℕ) (hn : 1 ≤ n) : v (mk n hn) = n := rfl

/-- `P` is a finite set of primes none of which divides `x`. -/
def Good (P : Finset ℕ) (x : ℕ) : Prop := ∀ p ∈ P, p.Prime ∧ ¬p ∣ x

/-- The set of points congruent to `x` modulo every `p ∈ P`. -/
def B (P : Finset ℕ) (x : ℕ) : Set Kirch := {y | ∀ p ∈ P, v y % p = x % p}

private theorem aux_generateOpen {t : Set Kirch.Carrier}
    (ht : GenerateOpen {S | ∃ p b : ℕ, p.Prime ∧ ¬p ∣ b ∧
      S = {x : Kirch.Carrier | x.val % p = b % p}} t) :
    ∀ c ∈ t, ∃ P, Good P c.val ∧
      ∀ d : Kirch.Carrier, (∀ p ∈ P, d.val % p = c.val % p) → d ∈ t := by
  induction ht with
  | basic s hs =>
    obtain ⟨p, b, hp, hpb, rfl⟩ := hs
    intro c hc
    have hc' : c.val % p = b % p := hc
    refine ⟨{p}, ?_, fun d hd ↦ ?_⟩
    · simp only [Good, Finset.mem_singleton, forall_eq]
      refine ⟨hp, fun h ↦ hpb ?_⟩
      rw [Nat.dvd_iff_mod_eq_zero] at h ⊢
      omega
    · have : d.val % p = c.val % p := hd p (Finset.mem_singleton_self p)
      show d.val % p = b % p
      rw [this, hc']
  | univ => exact fun c _ ↦ ⟨∅, by simp [Good], fun _ _ ↦ trivial⟩
  | inter s t _ _ ihs iht =>
    rintro c ⟨hs, ht⟩
    obtain ⟨P, hP, hPs⟩ := ihs c hs
    obtain ⟨P', hP', hP't⟩ := iht c ht
    refine ⟨P ∪ P', fun p hp ↦ ?_, fun d hd ↦ ⟨hPs d fun p hp ↦ hd p
      (Finset.mem_union_left _ hp), hP't d fun p hp ↦ hd p (Finset.mem_union_right _ hp)⟩⟩
    rcases Finset.mem_union.1 hp with h | h
    exacts [hP p h, hP' p h]
  | sUnion S _ ih =>
    rintro c ⟨s, hs, hc⟩
    obtain ⟨P, hP, hPs⟩ := ih s hs c hc
    exact ⟨P, hP, fun d hd ↦ ⟨s, hs, hPs d hd⟩⟩

theorem isOpen_B {P : Finset ℕ} {x : ℕ} (hP : Good P x) : IsOpen (B P x) := by
  have : B P x = ⋂ p ∈ P, {y : Kirch | v y % p = x % p} := by ext; simp [B]
  rw [this]
  refine isOpen_biInter_finset fun p hp ↦ ?_
  rw [WithTopology.isOpen_iff]
  exact GenerateOpen.basic _ ⟨p, x, (hP p hp).1, (hP p hp).2, rfl⟩

theorem mem_B_self (P : Finset ℕ) (x : Kirch) : x ∈ B P (v x) := fun _ _ ↦ rfl

theorem isOpen_iff' {s : Set Kirch} :
    IsOpen s ↔ ∀ a ∈ s, ∃ P, Good P (v a) ∧ B P (v a) ⊆ s := by
  refine ⟨fun hs a ha ↦ ?_, fun h ↦ isOpen_iff_forall_mem_open.2 fun a ha ↦ ?_⟩
  · obtain ⟨P, hP, hPs⟩ := aux_generateOpen ((WithTopology.isOpen_iff _).1 hs) a.ofTopology ha
    exact ⟨P, hP, fun y hy ↦ hPs y.ofTopology hy⟩
  · obtain ⟨P, hP, hPs⟩ := h a ha
    exact ⟨B P (v a), hPs, isOpen_B hP, mem_B_self P a⟩

theorem mem_nhds_iff' {s : Set Kirch} {a : Kirch} :
    s ∈ 𝓝 a ↔ ∃ P, Good P (v a) ∧ B P (v a) ⊆ s := by
  refine ⟨fun hs ↦ ?_, fun ⟨P, hP, hPs⟩ ↦ mem_of_superset
    ((isOpen_B hP).mem_nhds (mem_B_self P a)) hPs⟩
  obtain ⟨t, hts, ht, hat⟩ := mem_nhds_iff.1 hs
  obtain ⟨P, hP, hPt⟩ := isOpen_iff'.1 ht a hat
  exact ⟨P, hP, hPt.trans hts⟩

/-- Chinese remainder theorem for a finite set of primes, with arbitrarily large solutions. -/
theorem exists_crt (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (c : ℕ → ℕ) (N : ℕ) :
    ∃ n, N < n ∧ ∀ p ∈ S, n % p = c p % p := by
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset c id S (fun i hi ↦ (hS i hi).ne_zero)
    (fun i hi j hj hij ↦ (Nat.coprime_primes (hS i hi) (hS j hj)).2 hij)
  have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp ↦ (hS p hp).pos
  refine ⟨k + (N + 1) * ∏ p ∈ S, p, by nlinarith, fun p hp ↦ ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem id hp
  rw [show (N + 1) * ∏ p ∈ S, p = ((N + 1) * m) * p by simp only [id] at hm; rw [hm]; ring,
    Nat.add_mul_mod_self_right]
  exact hk p hp

theorem mem_closure_B {P : Finset ℕ} {x : ℕ} (hP : Good P x) {z : Kirch}
    (hz : z ∈ closure (B P x)) : ∀ p ∈ P, ¬p ∣ v z → v z % p = x % p := by
  intro p hp hpz
  have hG : Good {p} (v z) := by simpa [Good] using ⟨(hP p hp).1, hpz⟩
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hz _ (isOpen_B hG) (mem_B_self _ z)
  rw [← hy1 p (Finset.mem_singleton_self p), hy2 p hp]

theorem mem_closure_B_of {P : Finset ℕ} (hPp : ∀ p ∈ P, p.Prime) {x : ℕ} {z : Kirch}
    (h : ∀ p ∈ P, ¬p ∣ v z → v z % p = x % p) : z ∈ closure (B P x) := by
  classical
  refine mem_closure_iff_nhds.2 fun t ht ↦ ?_
  obtain ⟨R, hR, hRt⟩ := mem_nhds_iff'.1 ht
  obtain ⟨n, hn, hres⟩ := exists_crt (R ∪ P) (fun p hp ↦ by
      rcases Finset.mem_union.1 hp with h | h
      exacts [(hR p h).1, hPp p h])
    (fun p ↦ if p ∈ R then v z else x) 0
  refine ⟨mk n hn, hRt fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · simpa [hp] using hres p (Finset.mem_union_left _ hp)
  · have := hres p (Finset.mem_union_right _ hp)
    by_cases hpR : p ∈ R
    · simp only [hpR, ite_true] at this
      rw [v_mk, this, h p hp (hR p hpR).2]
    · simpa [hpR] using this

/-- Closures of nonempty open sets intersect. -/
theorem closure_inter_closure_nonempty {U V : Set Kirch} (hU : IsOpen U) (hV : IsOpen V)
    (hU' : U.Nonempty) (hV' : V.Nonempty) : (closure U ∩ closure V).Nonempty := by
  obtain ⟨a, ha⟩ := hU'
  obtain ⟨b, hb⟩ := hV'
  obtain ⟨P, hP, hPU⟩ := isOpen_iff'.1 hU a ha
  obtain ⟨P', hP', hP'V⟩ := isOpen_iff'.1 hV b hb
  obtain ⟨n, hn, hres⟩ := exists_crt (P ∪ P') (fun p hp ↦ by
      rcases Finset.mem_union.1 hp with h | h
      exacts [(hP p h).1, (hP' p h).1])
    (fun _ ↦ 0) 0
  refine ⟨mk n hn, closure_mono hPU (mem_closure_B_of (fun p hp ↦ (hP p hp).1) ?_),
    closure_mono hP'V (mem_closure_B_of (fun p hp ↦ (hP' p hp).1) ?_)⟩
  · intro p hp hpn
    exact absurd (Nat.dvd_of_mod_eq_zero (by simpa using hres p (Finset.mem_union_left _ hp)))
      hpn
  · intro p hp hpn
    exact absurd (Nat.dvd_of_mod_eq_zero (by simpa using hres p (Finset.mem_union_right _ hp)))
      hpn

/-! ### Connectedness -/

/-- Points with prescribed residues modulo the primes in `Q`, avoiding the finite set `F`. -/
def W (Q : Finset ℕ) (w : ℕ) (F : Finset ℕ) : Set Kirch :=
  {y | (∀ q ∈ Q, v y % q = w % q) ∧ v y ∉ F}

private theorem W_aux {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) {w : ℕ} {F : Finset ℕ}
    {u v' : Set Kirch} (hu : IsOpen u) {z y : Kirch} (hzW : z ∈ W Q w F) (hzu : z ∈ u)
    (hyW : y ∈ W Q w F) {P : Finset ℕ} (hP : Good P (v y)) (hdiv : ∀ p ∈ P, p ∉ Q → p ∣ v z)
    (hyv : B P (v y) ⊆ v') : (W Q w F ∩ (u ∩ v')).Nonempty := by
  classical
  obtain ⟨R, hR, hRu⟩ := mem_nhds_iff'.1 (hu.mem_nhds hzu)
  obtain ⟨n, hn, hres⟩ := exists_crt (Q ∪ R ∪ P) (by
      intro p hp
      simp only [Finset.mem_union] at hp
      rcases hp with (h | h) | h
      exacts [hQ p h, (hR p h).1, (hP p h).1])
    (fun p ↦ if p ∈ Q then w else if p ∈ R then v z else v y) (F.sup id)
  refine ⟨mk n (by omega), ⟨fun q hq ↦ ?_, ?_⟩, hRu fun p hp ↦ ?_, hyv fun p hp ↦ ?_⟩
  · simpa [hq] using hres q (by simp [hq])
  · intro hF
    have := Finset.le_sup (f := id) hF
    simp only [v_mk, id] at this
    omega
  · have := hres p (by simp [hp])
    by_cases hpQ : p ∈ Q
    · simp only [hpQ, ite_true] at this
      rw [v_mk, this, hzW.1 p hpQ]
    · simpa [hpQ, hp] using this
  · have := hres p (by simp [hp])
    by_cases hpQ : p ∈ Q
    · simp only [hpQ, ite_true] at this
      rw [v_mk, this, hyW.1 p hpQ]
    · by_cases hpR : p ∈ R
      · exact absurd (hdiv p hp hpQ) (hR p hpR).2
      · simpa [hpQ, hpR] using this

theorem isPreconnected_W {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) (w : ℕ) (F : Finset ℕ) :
    IsPreconnected (W Q w F) := by
  classical
  intro u v' hu hv hsub ⟨x, hxW, hxu⟩ ⟨y, hyW, hyv⟩
  obtain ⟨P, hP, hPu⟩ := mem_nhds_iff'.1 (hu.mem_nhds hxu)
  obtain ⟨P', hP', hP'v⟩ := mem_nhds_iff'.1 (hv.mem_nhds hyv)
  obtain ⟨n, hn, hres⟩ := exists_crt (Q ∪ P ∪ P') (by
      intro p hp
      simp only [Finset.mem_union] at hp
      rcases hp with (h | h) | h
      exacts [hQ p h, (hP p h).1, (hP' p h).1])
    (fun p ↦ if p ∈ Q then w else 0) (F.sup id)
  set z := mk n (by omega)
  have hzW : z ∈ W Q w F := by
    refine ⟨fun q hq ↦ by simpa [z, hq] using hres q (by simp [hq]), fun hF ↦ ?_⟩
    have := Finset.le_sup (f := id) hF
    simp only [z, v_mk, id] at this
    omega
  have hdiv : ∀ p, (p ∈ P ∨ p ∈ P') → p ∉ Q → p ∣ v z := fun p hp hpQ ↦
    Nat.dvd_of_mod_eq_zero (by simpa [z, hpQ] using hres p (by simp; tauto))
  rcases hsub hzW with hzu | hzv
  · exact W_aux hQ hu hzW hzu hyW hP' (fun p hp ↦ hdiv p (Or.inr hp)) hP'v
  · have := W_aux hQ hv hzW hzv hxW hP (fun p hp ↦ hdiv p (Or.inl hp)) hPu
    rwa [inter_comm v'] at this

theorem B_eq_W (P : Finset ℕ) (x : ℕ) : B P x = W P x ∅ := by
  ext y; simp [B, W]

/-! ### Regular open sets -/

theorem interior_closure_B {P : Finset ℕ} {x : ℕ} (hP : Good P x) (h2 : 2 ∉ P) :
    interior (closure (B P x)) = B P x := by
  classical
  refine subset_antisymm (fun z hz ↦ ?_) (interior_maximal subset_closure (isOpen_B hP))
  obtain ⟨R, hR, hRs⟩ := mem_nhds_iff'.1 (mem_interior_iff_mem_nhds.1 hz)
  intro p hp
  by_cases hpR : p ∈ R
  · exact mem_closure_B hP (hRs (mem_B_self R z)) p hp (hR p hpR).2
  exfalso
  have hp3 : 3 ≤ p := by
    have := (hP p hp).1.two_le
    have : p ≠ 2 := fun h ↦ h2 (h ▸ hp)
    omega
  set r := if x % p = 1 then 2 else 1 with hr
  obtain ⟨n, hn, hres⟩ := exists_crt (insert p R) (fun q hq ↦ by
      rcases Finset.mem_insert.1 hq with h | h
      exacts [h ▸ (hP p hp).1, (hR q h).1])
    (fun q ↦ if q ∈ R then v z else r) 0
  have hnp : n % p = r := by
    have := hres p (Finset.mem_insert_self _ _)
    simp only [hpR, ite_false] at this
    rw [this, Nat.mod_eq_of_lt (by split_ifs at hr <;> omega)]
  have hmem : mk n hn ∈ closure (B P x) := hRs fun q hq ↦ by
    simpa [hq] using hres q (Finset.mem_insert_of_mem hq)
  have := mem_closure_B hP hmem p hp (by
    rw [Nat.dvd_iff_mod_eq_zero]; simp only [v_mk, hnp]; split_ifs at hr <;> omega)
  simp only [v_mk, hnp] at this
  split_ifs at hr <;> omega

/-- The point `1`. -/
def one : Kirch := mk 1 le_rfl

/-- The point `2`. -/
def two : Kirch := mk 2 (by norm_num)

/-- The odd numbers. -/
def odds : Set Kirch := {y | v y % 2 = 1}

theorem odds_eq : odds = B {2} 1 := by ext; simp [odds, B]

theorem isOpen_odds : IsOpen odds := by
  rw [odds_eq]; exact isOpen_B (by simp [Good, Nat.prime_two])

theorem not_regular_one {O : Set Kirch} (hO : IsOpen O) (hreg : interior (closure O) = O)
    (h1 : one ∈ O) (hsub : O ⊆ odds) : False := by
  classical
  obtain ⟨P, hP, hPO⟩ := isOpen_iff'.1 hO one h1
  obtain ⟨n, hn, hres⟩ := exists_crt (insert 2 P) (fun q hq ↦ by
      rcases Finset.mem_insert.1 hq with h | h
      exacts [h ▸ Nat.prime_two, (hP q h).1])
    (fun q ↦ if q = 2 then 0 else 1) 0
  have hR : Good (P.erase 2) n := fun p hp ↦ by
    have hp2 := Finset.ne_of_mem_erase hp
    have hpP := Finset.mem_of_mem_erase hp
    refine ⟨(hP p hpP).1, fun hd ↦ ?_⟩
    have h1 := hres p (Finset.mem_insert_of_mem hpP)
    simp only [hp2, ite_false] at h1
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    have h2 := (hP p hpP).1.two_le
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at h1
    omega
  have hz : mk n hn ∈ interior (closure (B P 1)) := by
    refine mem_interior.2 ⟨B (P.erase 2) n, fun y hy ↦ ?_, isOpen_B hR, mem_B_self _ _⟩
    refine mem_closure_B_of (fun p hp ↦ (hP p hp).1) fun p hp hpy ↦ ?_
    by_cases hp2 : p = 2
    · subst hp2; rw [Nat.dvd_iff_mod_eq_zero] at hpy; omega
    · rw [hy p (Finset.mem_erase.2 ⟨hp2, hp⟩)]
      simpa [hp2] using hres p (Finset.mem_insert_of_mem hp)
  have := hsub (hreg ▸ interior_mono (closure_mono hPO) hz)
  have h2 := hres 2 (Finset.mem_insert_self _ _)
  simp only [odds, mem_ofPred_eq, v_mk] at this
  simp at h2
  omega

/-! ### Continuous self-maps -/

/-- The self-map of `Kirch` induced by a map `g : ℕ → ℕ` preserving positivity. -/
def lift (g : ℕ → ℕ) (hg : ∀ n, 1 ≤ n → 1 ≤ g n) (x : Kirch) : Kirch :=
  mk (g (v x)) (hg _ (one_le_v x))

theorem continuous_lift (g : ℕ → ℕ) (hg : ∀ n, 1 ≤ n → 1 ≤ g n) (hdvd : ∀ n, n ∣ g n)
    (hmod : ∀ m n p, m % p = n % p → g m % p = g n % p) : Continuous (lift g hg) := by
  refine continuous_def.2 fun s hs ↦ isOpen_iff'.2 fun a ha ↦ ?_
  obtain ⟨P, hP, hPs⟩ := isOpen_iff'.1 hs _ ha
  exact ⟨P, fun p hp ↦ ⟨(hP p hp).1, fun h ↦ (hP p hp).2 (h.trans (hdvd _))⟩,
    fun y hy ↦ hPs fun p hp ↦ hmod _ _ _ (hy p hp)⟩

/-- `F c n = ∑_{k ≤ n} c k * n.descFactorial k`. -/
def F (c : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), c k * n.descFactorial k

theorem F_eq (c : ℕ → ℕ) {n M : ℕ} (h : n ≤ M) :
    F c n = ∑ k ∈ Finset.range (M + 1), c k * n.descFactorial k := by
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k hk hk' ↦ ?_
  simp only [Finset.mem_range] at hk hk'
  rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega), mul_zero]

theorem F_mod (c : ℕ → ℕ) {m n p : ℕ} (h : m % p = n % p) : F c m % p = F c n % p := by
  rw [F_eq c (le_max_left m n), F_eq c (le_max_right m n)]
  have h' : (m : ℤ) ≡ n [ZMOD p] := Int.natCast_modEq_iff.2 h
  refine Int.natCast_modEq_iff.1 ((Int.modEq_iff_dvd).2 ?_)
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ ↦ ?_
  rw [← mul_sub, ← descPochhammer_eval_eq_descFactorial ℤ n k,
    ← descPochhammer_eval_eq_descFactorial ℤ m k]
  exact dvd_mul_of_dvd_right ((Int.modEq_iff_dvd.1 h').trans (Polynomial.sub_dvd_eval_sub _ _ _))
    _

theorem le_F {c : ℕ → ℕ} (hc : c 1 = 1) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ F c n := by
  have : c 1 * n.descFactorial 1 ≤ F c n :=
    Finset.single_le_sum (f := fun k ↦ c k * n.descFactorial k) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  simp [hc] at this
  omega

theorem dvd_F {c : ℕ → ℕ} (hc : c 0 = 0) (n : ℕ) : n ∣ F c n := by
  refine Finset.dvd_sum fun k _ ↦ ?_
  rcases k with _ | k
  · simp [hc]
  · rcases n with _ | n
    · simp
    · rw [Nat.succ_descFactorial_succ]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem F_injective {c c' : ℕ → ℕ} (h0 : c 0 = c' 0) (h : ∀ n, 1 ≤ n → F c n = F c' n) :
    c = c' := by
  funext k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · exact h0
    · have := h (k + 1) (by omega)
      unfold F at this
      rw [Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ _ (k + 1),
        Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_range.1 hj)],
        Nat.descFactorial_self] at this
      exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) (Nat.add_left_cancel this)

/-- Coefficients encoding a binary sequence. -/
def coeff (b : ℕ → Bool) (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k = 1 then 1 else (b (k - 2)).toNat

/-! ### Traits -/

/-- S000053 has P000003. -/
@[pibase_trait]
theorem t2Space : T2Space Kirch := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (v x + v y + 1)
  have hx := one_le_v x
  have hy := one_le_v y
  have hG : ∀ z : Kirch, v z < p → Good {p} (v z) := fun z hz ↦ by
    simp only [Good, Finset.mem_singleton, forall_eq]
    exact ⟨hpp, fun hd ↦ by have := Nat.le_of_dvd (one_le_v z) hd; omega⟩
  refine ⟨B {p} (v x), B {p} (v y), isOpen_B (hG x (by omega)), isOpen_B (hG y (by omega)),
    mem_B_self _ _, mem_B_self _ _, Set.disjoint_left.2 fun z h1 h2 ↦ hxy (v_injective ?_)⟩
  have := (h1 p (Finset.mem_singleton_self p)).symm.trans (h2 p (Finset.mem_singleton_self p))
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

/-- S000053 has P000004 false. -/
@[pibase_trait]
theorem not_t25Space : ¬T25Space Kirch := by
  intro h
  have hne : one ≠ two := fun h ↦ by simpa [one, two] using congrArg v h
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.disjoint_iff.1 (h.t2_5 hne)
  rw [mem_lift'_sets (monotone_closure Kirch)] at hU
  rw [mem_lift'_sets (monotone_closure Kirch)] at hV
  obtain ⟨s, hs, hsU⟩ := hU
  obtain ⟨t, ht, htV⟩ := hV
  obtain ⟨z, hz1, hz2⟩ := closure_inter_closure_nonempty isOpen_interior isOpen_interior
    ⟨_, mem_interior_iff_mem_nhds.2 hs⟩ ⟨_, mem_interior_iff_mem_nhds.2 ht⟩
  exact Set.disjoint_left.1 hUV (hsU (closure_mono interior_subset hz1))
    (htV (closure_mono interior_subset hz2))

/-- S000053 has P000010 false. -/
@[pibase_trait]
theorem not_semiregularSpace : ¬SemiregularSpace Kirch := by
  rintro ⟨𝓑, hB, hreg⟩
  obtain ⟨O, hO, h1O, hOs⟩ := hB.exists_subset_of_mem_open (a := one) (by simp [one, odds])
    isOpen_odds
  exact not_regular_one (hB.isOpen hO) (hreg O hO) h1O hOs

/-- S000053 has P000027. -/
@[pibase_trait]
theorem secondCountableTopology : SecondCountableTopology Kirch := by
  have hB : IsTopologicalBasis {s : Set Kirch | ∃ P x, Good P x ∧ s = B P x} := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ ⟨P, x, hP, h⟩ ↦ h ▸ isOpen_B hP)
      fun a u hau hu ↦ ?_
    obtain ⟨P, hP, hPu⟩ := isOpen_iff'.1 hu a hau
    exact ⟨B P (v a), ⟨P, v a, hP, rfl⟩, mem_B_self _ _, hPu⟩
  refine hB.secondCountableTopology ((countable_range fun q : Finset ℕ × ℕ ↦ B q.1 q.2).mono ?_)
  rintro _ ⟨P, x, -, rfl⟩
  exact ⟨(P, x), rfl⟩

/-- S000053 has P000041. -/
@[pibase_trait]
theorem locallyConnectedSpace : LocallyConnectedSpace Kirch := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro x U hU
  obtain ⟨P, hP, hPU⟩ := mem_nhds_iff'.1 hU
  refine ⟨B P (v x), hPU, isOpen_B hP, mem_B_self _ _, ⟨x, mem_B_self _ _⟩, ?_⟩
  rw [B_eq_W]
  exact isPreconnected_W (fun p hp ↦ (hP p hp).1) _ _

/-- S000053 has P000044 false. -/
@[pibase_trait]
theorem not_biconnectedSpace : ¬BiconnectedSpace Kirch := by
  intro h
  have hQ : ∀ q ∈ ({2} : Finset ℕ), q.Prime := by simp [Nat.prime_two]
  refine h.not_partition (W {2} 1 ∅) (W {2} 0 ∅) ?_ ?_ (isPreconnected_W hQ _ _)
    (isPreconnected_W hQ _ _) ⟨mk 1 le_rfl, ?_, mk 3 (by norm_num), ?_, ?_⟩
    ⟨mk 2 (by norm_num), ?_, mk 4 (by norm_num), ?_, ?_⟩
  · refine Set.disjoint_left.2 fun y h1 h2 ↦ ?_
    have := (h1.1 2 (by simp)).symm.trans (h2.1 2 (by simp))
    simp at this
  · ext y
    simp only [W, Finset.mem_singleton, forall_eq, Finset.notMem_empty, not_false_eq_true,
      and_true, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    omega
  all_goals simp [W, ← v_injective.ne_iff]

/-- S000053 has P000060. -/
@[pibase_trait]
theorem stronglyConnectedSpace : StronglyConnectedSpace Kirch := by
  refine ⟨fun f x y ↦ ?_⟩
  by_contra hne
  set d := dist (f x) (f y) / 3 with hd
  have hd0 : 0 < d := by have := dist_pos.2 hne; positivity
  have hcl : ∀ a : Kirch,
      closure (f ⁻¹' Metric.ball (f a) d) ⊆ f ⁻¹' Metric.closedBall (f a) d :=
    fun a ↦ closure_minimal (preimage_mono Metric.ball_subset_closedBall)
      (Metric.isClosed_closedBall.preimage f.continuous)
  obtain ⟨z, hz1, hz2⟩ := closure_inter_closure_nonempty
    (Metric.isOpen_ball.preimage f.continuous) (Metric.isOpen_ball.preimage f.continuous)
    ⟨x, Metric.mem_ball_self hd0⟩ ⟨y, Metric.mem_ball_self hd0⟩
  have h1 : dist (f z) (f x) ≤ d := hcl x hz1
  have h2 : dist (f z) (f y) ≤ d := hcl y hz2
  have := dist_triangle_left (f x) (f y) (f z)
  linarith

/-- S000053 has P000086 false. -/
@[pibase_trait]
theorem not_homogeneousSpace : ¬HomogeneousSpace Kirch := by
  rintro ⟨h⟩
  obtain ⟨φ, hφ⟩ := h two one
  have hmem : two ∈ φ ⁻¹' odds := by simp [hφ, odds, one]
  obtain ⟨P, hP, hPs⟩ := isOpen_iff'.1 (isOpen_odds.preimage φ.continuous) two hmem
  have h2 : 2 ∉ P := fun h ↦ (hP 2 h).2 (by simp [two])
  refine not_regular_one (φ.isOpenMap _ (isOpen_B hP)) ?_ ⟨two, mem_B_self _ _, hφ⟩
    (by rintro _ ⟨y, hy, rfl⟩; exact hPs hy)
  rw [← φ.image_closure, ← φ.image_interior, interior_closure_B hP h2]

/-- S000053 has P000089 false. -/
@[pibase_trait]
theorem not_fixedPointProperty : ¬FixedPointProperty Kirch := by
  rintro ⟨h⟩
  have hg : ∀ n, 1 ≤ n → 1 ≤ 2 * n := fun n hn ↦ by omega
  obtain ⟨x, hx⟩ := h ⟨lift (2 * ·) hg, continuous_lift _ hg (fun n ↦ dvd_mul_left n 2)
    fun m n p hmn ↦ by rw [Nat.mul_mod, hmn, ← Nat.mul_mod]⟩
  have := congrArg v hx
  simp only [ContinuousMap.coe_mk, lift, v_mk] at this
  have := one_le_v x
  omega

/-- S000053 has P000138 false. -/
@[pibase_trait]
theorem not_countablyManySelfMaps : ¬CountablyManySelfMaps Kirch := by
  have hU : Uncountable (ℕ → Bool) := by
    rw [← Cardinal.aleph0_lt_mk_iff]; simpa using Cardinal.aleph0_lt_continuum
  rintro ⟨h⟩
  have hc1 : ∀ b, coeff b 1 = 1 := fun b ↦ by simp [coeff]
  have hc0 : ∀ b, coeff b 0 = 0 := fun b ↦ by simp [coeff]
  let Φ : (ℕ → Bool) → C(Kirch, Kirch) := fun b ↦
    ⟨lift (F (coeff b)) fun n hn ↦ le_F (hc1 b) hn,
      continuous_lift _ _ (dvd_F (hc0 b)) fun _ _ _ h ↦ F_mod _ h⟩
  have hΦ : Function.Injective Φ := fun b b' hbb' ↦ by
    have hF := F_injective ((hc0 b).trans (hc0 b').symm) fun n hn ↦
      congrArg v (DFunLike.congr_fun hbb' (mk n hn))
    funext k
    have := congrFun hF (k + 2)
    simp only [coeff, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ite_false,
      Nat.add_sub_cancel] at this
    simp only [show k + 2 ≠ 1 by omega, ite_false] at this
    revert this; cases b k <;> cases b' k <;> simp
  have : Countable (ℕ → Bool) := hΦ.countable
  exact Uncountable.not_countable this

/-- S000053 has P000181. -/
@[pibase_trait]
theorem countablyInfinite : CountablyInfinite Kirch where
  toCountable := v_injective.countable
  toInfinite := Infinite.of_injective (fun n : ℕ ↦ mk (n + 1) (by omega))
    fun m n h ↦ by simpa using congrArg v h

/-- S000053 has P000204 false. -/
@[pibase_trait]
theorem not_hasCutPoint : ¬HasCutPoint Kirch := by
  intro h
  obtain ⟨p, hp⟩ := h.exists_cutPoint
  apply hp
  have : ({p}ᶜ : Set Kirch) = W ∅ 0 {v p} := by
    ext y; simp [W, v_injective.eq_iff]
  rw [this]
  exact isPreconnected_W (by simp) _ _

end PiBase.Kirch
