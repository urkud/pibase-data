module

public import Mathlib
public import PiBase.Lemmas.DeletedRadius
public import PiBase.Properties.InjectivelyPathConnectedSpace

/-!
# `DeletedRadius` is locally injectively path connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.DeletedRadius

/-- The set `ofT ⁻¹' disc c r` as a subset of `DeletedRadius`. -/
def DSet (c : ℝ × ℝ) (r : ℝ) : Set DeletedRadius := ofT ⁻¹' disc c r

lemma isOpen_DSet (c : ℝ × ℝ) {r : ℝ} (hr : 0 < r) : IsOpen (DSet c r) :=
  isOpen_ofT_preimage_iff.2 (isOpen_disc hr)

/-- A path through the slit disc, given by a function of the interval. -/
lemma exists_path_of_fun (c : ℝ × ℝ) (r : ℝ) (f : ℝ → ℝ × ℝ) (hf : Continuous f)
    (hball : ∀ t, 0 ≤ t → t ≤ 1 → f t ∈ ball c r)
    (hrad : ∀ t, 0 ≤ t → t ≤ 1 → (f t).2 = c.2 → ¬ c.1 < (f t).1)
    (hy : ∀ t, 0 ≤ t → t ≤ 1 → ∀ᶠ s in 𝓝 t, (f s).2 = (f t).2 → s = t)
    (hinj : ∀ s t, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → f s = f t → s = t)
    (x y : DSet c r) (hx : ofT x.1 = f 0) (hy' : ofT y.1 = f 1) :
    ∃ γ : Path x y, Function.Injective γ := by
  have hmem : ∀ s : unitInterval, toT (f s) ∈ DSet c r := fun s ↦
    ⟨hball s s.2.1 s.2.2, fun h ↦ hrad s s.2.1 s.2.2 h.1 h.2⟩
  have hcont : Continuous (fun s : unitInterval ↦ toT (f s)) := by
    refine continuous_toT_comp (hf.comp continuous_subtypeVal) fun t ↦ ?_
    have := (continuous_subtypeVal.tendsto t).eventually (hy t t.2.1 t.2.2)
    filter_upwards [this] with s hs hrs
    have := hs hrs.1
    have h2 : (s : ℝ) = t := this
    exact absurd hrs.2 (by simp [h2])
  let γ : Path x y :=
    { toFun := fun s ↦ ⟨toT (f s), hmem s⟩
      continuous_toFun := hcont.subtype_mk _
      source' := Subtype.ext (by
        show toT (f 0) = x.1
        rw [← hx])
      target' := Subtype.ext (by
        show toT (f 1) = y.1
        rw [← hy']) }
  refine ⟨γ, fun s t hst ↦ ?_⟩
  have h1 : f s = f t := congrArg (fun z : DSet c r ↦ ofT z.1) hst
  exact Subtype.ext (hinj s t s.2.1 s.2.2 t.2.1 t.2.2 h1)

/-- The straight segment from `a` to `b`. -/
def lseg (a b : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))

lemma continuous_lseg (a b : ℝ × ℝ) : Continuous (lseg a b) := by
  unfold lseg; fun_prop

lemma lseg_zero (a b : ℝ × ℝ) : lseg a b 0 = a := by simp [lseg]

lemma lseg_one (a b : ℝ × ℝ) : lseg a b 1 = b := by simp [lseg]

lemma lseg_mem_ball {a b c : ℝ × ℝ} {r : ℝ} (ha : a ∈ ball c r) (hb : b ∈ ball c r) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : lseg a b t ∈ ball c r := by
  have ha' : (a.1 - c.1) ^ 2 + (a.2 - c.2) ^ 2 < r ^ 2 := ha
  have hb' : (b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2 < r ^ 2 := hb
  show (a.1 + t * (b.1 - a.1) - c.1) ^ 2 + (a.2 + t * (b.2 - a.2) - c.2) ^ 2 < r ^ 2
  have h2 := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (a.1 - b.1))
  have h3 := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (a.2 - b.2))
  have hpos : 0 < (1 - t) * (r ^ 2 - ((a.1 - c.1) ^ 2 + (a.2 - c.2) ^ 2)) +
      t * (r ^ 2 - ((b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2)) := by
    rcases le_or_gt t (1 / 2) with h | h
    · have := mul_pos (by linarith : (0 : ℝ) < 1 - t) (sub_pos.2 ha')
      have := mul_nonneg h0 (sub_pos.2 hb').le
      linarith
    · have := mul_pos (by linarith : (0 : ℝ) < t) (sub_pos.2 hb')
      have := mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 ha').le
      linarith
  nlinarith

lemma lseg_snd_inj {a b : ℝ × ℝ} (h : a.2 ≠ b.2) {s t : ℝ} (hst : (lseg a b s).2 = (lseg a b t).2) :
    s = t := by
  simp only [lseg] at hst
  have : (s - t) * (b.2 - a.2) = 0 := by linarith
  rcases mul_eq_zero.1 this with h' | h'
  · linarith
  · exact absurd (by linarith) h

/-- The two-segment path `a → m → b`. -/
noncomputable def plin (a m b : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  if t ≤ 1 / 2 then lseg a m (2 * t) else lseg m b (2 * t - 1)

lemma continuous_plin (a m b : ℝ × ℝ) : Continuous (plin a m b) := by
  refine Continuous.if_le ((continuous_lseg a m).comp (by fun_prop))
    ((continuous_lseg m b).comp (by fun_prop)) continuous_id continuous_const ?_
  intro t ht
  have : t = 1 / 2 := ht
  subst this
  norm_num [lseg]

lemma plin_zero (a m b : ℝ × ℝ) : plin a m b 0 = a := by simp [plin, lseg_zero]

lemma plin_one (a m b : ℝ × ℝ) : plin a m b 1 = b := by
  have : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
  simp only [plin, this, ↓reduceIte]
  norm_num [lseg_one]

lemma lseg_inj {a b : ℝ × ℝ} (hab : a ≠ b) {s t : ℝ} (hst : lseg a b s = lseg a b t) : s = t := by
  have h1 := congrArg Prod.fst hst
  have h2 := congrArg Prod.snd hst
  simp only [lseg] at h1 h2
  by_contra hne
  apply hab
  have : (s - t) ≠ 0 := sub_ne_zero.2 hne
  refine Prod.ext ?_ ?_
  · have : (s - t) * (b.1 - a.1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h ‹s - t ≠ 0›
    · linarith
  · have : (s - t) * (b.2 - a.2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h ‹s - t ≠ 0›
    · linarith

lemma plin_mem_ball {a m b c : ℝ × ℝ} {r : ℝ} (ha : a ∈ ball c r) (hm : m ∈ ball c r)
    (hb : b ∈ ball c r) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : plin a m b t ∈ ball c r := by
  unfold plin
  split_ifs with h
  · exact lseg_mem_ball ha hm (by linarith) (by linarith)
  · exact lseg_mem_ball hm hb (by linarith) (by linarith)

lemma plin_y_local {a m b : ℝ × ℝ} (h1 : a.2 ≠ m.2) (h2 : m.2 ≠ b.2) (t : ℝ) :
    ∀ᶠ s in 𝓝 t, (plin a m b s).2 = (plin a m b t).2 → s = t := by
  rcases lt_trichotomy t (1 / 2) with ht | ht | ht
  · filter_upwards [Iio_mem_nhds ht] with s hs hst
    have hs' : s ≤ 1 / 2 := le_of_lt hs
    simp only [plin, hs', ht.le, ↓reduceIte] at hst
    have := lseg_snd_inj h1 hst
    linarith
  · refine Filter.Eventually.of_forall fun s hst ↦ ?_
    subst ht
    by_cases hs : s ≤ 1 / 2
    · have e1 : lseg a m (2 * (1 / 2)) = m := by
        rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, lseg_one]
      simp only [plin, hs, le_refl, ↓reduceIte, e1] at hst
      have e2 : (lseg a m (2 * (1 / 2))).2 = m.2 := by rw [e1]
      have := lseg_snd_inj h1 (b := m) (s := 2 * s) (t := 1) (by
        rw [lseg_one]; simpa [plin, hs, e1] using hst)
      linarith
    · have e1 : lseg a m (2 * (1 / 2)) = m := by
        rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, lseg_one]
      simp only [plin, hs, le_refl, ↓reduceIte, e1] at hst
      have := lseg_snd_inj h2 (a := m) (b := b) (s := 2 * s - 1) (t := 0)
        (by rw [lseg_zero]; exact hst)
      exact (hs (by linarith)).elim
  · filter_upwards [Ioi_mem_nhds ht] with s hs hst
    have hs' : ¬ s ≤ 1 / 2 := not_le.2 hs
    have ht' : ¬ t ≤ 1 / 2 := not_le.2 ht
    simp only [plin, hs', ht', ↓reduceIte] at hst
    have := lseg_snd_inj h2 hst
    linarith

lemma plin_inj {a m b : ℝ × ℝ} (hA : a ≠ m) (hB : m ≠ b)
    (H : ∀ u v, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → lseg a m u = lseg m b v → u = 1 ∧ v = 0)
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hst : plin a m b s = plin a m b t) : s = t := by
  by_cases hs : s ≤ 1 / 2 <;> by_cases ht : t ≤ 1 / 2
  · simp only [plin, hs, ht, ↓reduceIte] at hst
    have := lseg_inj hA hst
    linarith
  · simp only [plin, hs, ht, ↓reduceIte] at hst
    have := H _ _ (by linarith) (by linarith) (by linarith) (by linarith) hst
    linarith [this.1, this.2]
  · simp only [plin, hs, ht, ↓reduceIte] at hst
    have := H _ _ (by linarith) (by linarith) (by linarith) (by linarith) hst.symm
    linarith [this.1, this.2]
  · simp only [plin, hs, ht, ↓reduceIte] at hst
    have := lseg_inj hB hst
    linarith

lemma H_opp {a m b : ℝ × ℝ} (h : (a.2 - m.2) * (b.2 - m.2) < 0) :
    ∀ u v, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → lseg a m u = lseg m b v → u = 1 ∧ v = 0 := by
  intro u v hu0 hu1 hv0 hv1 huv
  have h2 := congrArg Prod.snd huv
  simp only [lseg] at h2
  have e : (1 - u) * (a.2 - m.2) = v * (b.2 - m.2) := by linarith
  have e2 : (1 - u) * ((a.2 - m.2) * (b.2 - m.2)) = v * (b.2 - m.2) ^ 2 := by
    calc (1 - u) * ((a.2 - m.2) * (b.2 - m.2)) = ((1 - u) * (a.2 - m.2)) * (b.2 - m.2) := by ring
      _ = v * (b.2 - m.2) ^ 2 := by rw [e]; ring
  have hq : 0 < (b.2 - m.2) ^ 2 := by
    have : b.2 - m.2 ≠ 0 := by
      intro h0; rw [h0] at h; simp at h
    positivity
  have h3 : (1 - u) * ((a.2 - m.2) * (b.2 - m.2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) h.le
  have h4 : 0 ≤ v * (b.2 - m.2) ^ 2 := by positivity
  have h5 : v * (b.2 - m.2) ^ 2 = 0 := by linarith
  have h6 : (1 - u) * ((a.2 - m.2) * (b.2 - m.2)) = 0 := by linarith
  refine ⟨?_, ?_⟩
  · rcases mul_eq_zero.1 h6 with h7 | h7
    · linarith
    · exact absurd h7 h.ne
  · rcases mul_eq_zero.1 h5 with h7 | h7
    · exact h7
    · exact absurd h7 hq.ne'

lemma H_same {a m b : ℝ × ℝ} (hy : a.2 = b.2) (hx : a.1 ≠ b.1) (hm : m.2 ≠ a.2) :
    ∀ u v, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → lseg a m u = lseg m b v → u = 1 ∧ v = 0 := by
  intro u v hu0 hu1 hv0 hv1 huv
  have h1 := congrArg Prod.fst huv
  have h2 := congrArg Prod.snd huv
  simp only [lseg] at h1 h2
  have hne : m.2 - a.2 ≠ 0 := sub_ne_zero.2 hm
  have e : (1 - u - v) * (a.2 - m.2) = 0 := by rw [← hy] at h2; nlinarith
  have hv : v = 1 - u := by
    rcases mul_eq_zero.1 e with h | h
    · linarith
    · exact absurd (by linarith) hne
  subst hv
  have e2 : (1 - u) * (a.1 - b.1) = 0 := by linarith
  have hu : u = 1 := by
    rcases mul_eq_zero.1 e2 with h | h
    · linarith
    · exact absurd h (sub_ne_zero.2 hx)
  exact ⟨hu, by linarith⟩

lemma plin_rad_hub {a m b c : ℝ × ℝ} (hm2 : m.2 = c.2) (hm1 : m.1 ≤ c.1) (ha : a.2 ≠ c.2)
    (hb : b.2 ≠ c.2) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (h : (plin a m b t).2 = c.2) :
    ¬ c.1 < (plin a m b t).1 := by
  by_cases ht : t ≤ 1 / 2
  · simp only [plin, ht, ↓reduceIte, lseg] at h ⊢
    have e : (1 - 2 * t) * (a.2 - m.2) = 0 := by linarith
    rcases mul_eq_zero.1 e with h' | h'
    · have : t = 1 / 2 := by linarith
      subst this
      norm_num
      linarith
    · exact absurd (by linarith) ha
  · simp only [plin, ht, ↓reduceIte, lseg] at h ⊢
    have e : (2 * t - 1) * (b.2 - m.2) = 0 := by linarith
    rcases mul_eq_zero.1 e with h' | h'
    · exact absurd h' (by linarith [not_le.1 ht])
    · exact absurd (by linarith) hb

lemma plin_rad_apex {a m b c : ℝ × ℝ} (hm2 : m.2 ≠ c.2) (ha2 : a.2 = c.2) (hb2 : b.2 = c.2)
    (ha1 : a.1 ≤ c.1) (hb1 : b.1 ≤ c.1) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (h : (plin a m b t).2 = c.2) : ¬ c.1 < (plin a m b t).1 := by
  by_cases ht : t ≤ 1 / 2
  · simp only [plin, ht, ↓reduceIte, lseg] at h ⊢
    have e : (2 * t) * (m.2 - a.2) = 0 := by linarith
    rcases mul_eq_zero.1 e with h' | h'
    · have : t = 0 := by linarith
      subst this
      simpa using ha1
    · exact absurd (by linarith) hm2
  · simp only [plin, ht, ↓reduceIte, lseg] at h ⊢
    have e : (2 - 2 * t) * (m.2 - b.2) = 0 := by linarith
    rcases mul_eq_zero.1 e with h' | h'
    · have : t = 1 := by linarith
      subst this
      norm_num
      linarith
    · exact absurd (by linarith) hm2

/-- The slit discs are injectively path connected. -/
lemma injectivelyPathConnected_DSet (c : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    InjectivelyPathConnectedSpace (DSet c r) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  set a := ofT x.1 with ha_def
  set b := ofT y.1 with hb_def
  have ha : a ∈ disc c r := x.2
  have hb : b ∈ disc c r := y.2
  have hab : a ≠ b := fun h ↦ hxy (Subtype.ext (WithTopology.ofTopology_injective _ h))
  set m : ℝ × ℝ := (c.1 - r / 2, c.2) with hm
  have hmball : m ∈ ball c r := by
    show (c.1 - r / 2 - c.1) ^ 2 + (c.2 - c.2) ^ 2 < r ^ 2
    nlinarith
  -- the general polyline
  have key : ∀ m' : ℝ × ℝ, m' ∈ ball c r → a.2 ≠ m'.2 → m'.2 ≠ b.2 →
      (∀ u v, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → lseg a m' u = lseg m' b v → u = 1 ∧ v = 0) →
      (∀ t, 0 ≤ t → t ≤ 1 → (plin a m' b t).2 = c.2 → ¬ c.1 < (plin a m' b t).1) →
      ∃ γ : Path x y, Function.Injective γ := by
    intro m' hm' h1 h2 H hrad
    refine exists_path_of_fun c r (plin a m' b) (continuous_plin a m' b)
      (fun t h0 h1' ↦ plin_mem_ball ha.1 hm' hb.1 h0 h1') hrad
      (fun t _ _ ↦ plin_y_local h1 h2 t)
      (fun s t h0 h1' h2' h3 h ↦ plin_inj (fun h ↦ h1 (by rw [h])) (fun h ↦ h2 (by rw [h])) H h0 h1'
        h2' h3 h)
      x y (plin_zero a m' b).symm (plin_one a m' b).symm
  by_cases hA : a.2 ≠ b.2 ∧ ∀ t, 0 ≤ t → t ≤ 1 → (lseg a b t).2 = c.2 → ¬ c.1 < (lseg a b t).1
  · exact exists_path_of_fun c r (lseg a b) (continuous_lseg a b)
      (fun t h0 h1 ↦ lseg_mem_ball ha.1 hb.1 h0 h1) (fun t h0 h1 ↦ hA.2 t h0 h1)
      (fun t _ _ ↦ Filter.Eventually.of_forall fun s h ↦ lseg_snd_inj hA.1 h)
      (fun s t _ _ _ _ h ↦ lseg_inj hab h) x y (lseg_zero a b).symm (lseg_one a b).symm
  · by_cases hy : a.2 = b.2
    · have hx : a.1 ≠ b.1 := fun h ↦ hab (Prod.ext h hy)
      have ha1 : a.2 = c.2 → a.1 ≤ c.1 := fun h ↦ not_lt.1 fun h' ↦ ha.2 ⟨h, h'⟩
      have hb1 : b.2 = c.2 → b.1 ≤ c.1 := fun h ↦ not_lt.1 fun h' ↦ hb.2 ⟨h, h'⟩
      by_cases hc : a.2 = c.2
      · -- both points on the horizontal line through the center: use an apex above
        have hmid : lseg a b (1 / 2) ∈ ball c r :=
          lseg_mem_ball ha.1 hb.1 (by norm_num) (by norm_num)
        set κ := r ^ 2 - ((a.1 + (1 / 2) * (b.1 - a.1) - c.1) ^ 2 + 0) with hκ
        have hmid' : (a.1 + (1 / 2) * (b.1 - a.1) - c.1) ^ 2 + (a.2 + 1 / 2 * (b.2 - a.2) - c.2) ^ 2
            < r ^ 2 := hmid
        have hκ0 : 0 < κ := by
          have : a.2 + 1 / 2 * (b.2 - a.2) - c.2 = 0 := by rw [← hy]; linarith
          rw [this] at hmid'
          linarith
        set δ := min 1 κ / 2 with hδ
        have hδ0 : 0 < δ := by positivity
        have hδ1 : δ ≤ 1 / 2 := by have := min_le_left 1 κ; linarith
        have hδκ : δ ≤ κ / 2 := by have := min_le_right 1 κ; linarith
        set u : ℝ × ℝ := (a.1 + (1 / 2) * (b.1 - a.1), c.2 + δ) with hu
        have huball : u ∈ ball c r := by
          show (a.1 + (1 / 2) * (b.1 - a.1) - c.1) ^ 2 + (c.2 + δ - c.2) ^ 2 < r ^ 2
          have : (c.2 + δ - c.2) ^ 2 < κ := by nlinarith
          linarith
        refine key u huball (by simp [hu, hc]; linarith) (by simp [hu, ← hy, hc]; linarith)
          (H_same hy hx (by simp [hu, hc]; linarith))
          (fun t h0 h1 h ↦ plin_rad_apex (by simp [hu]; linarith) hc (hy ▸ hc) (ha1 hc)
            (hb1 (hy ▸ hc)) h0 h1 h)
      · refine key m hmball (by simp [hm, hc]) (by simp [hm, ← hy]; exact fun h ↦ hc h.symm)
          (H_same hy hx (by simp [hm]; exact Ne.symm hc))
          (fun t h0 h1 h ↦ plin_rad_hub (by simp [hm]) (by simp [hm]; linarith) hc (hy ▸ hc) h0
            h1 h)
    · have hcross : ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ (lseg a b t).2 = c.2 ∧ c.1 < (lseg a b t).1 := by
        by_contra hcon
        push Not at hcon
        exact hA ⟨hy, fun t h0 h1 h ↦ not_lt.2 (hcon t h0 h1 h)⟩
      obtain ⟨t, h0, h1, hty, htx⟩ := hcross
      simp only [lseg] at hty htx
      have ht0 : t ≠ 0 := by
        rintro rfl
        exact ha.2 ⟨by simpa using hty, by simpa using htx⟩
      have ht1 : t ≠ 1 := by
        rintro rfl
        exact hb.2 ⟨by simpa using hty, by simpa using htx⟩
      have ht0' : 0 < t := lt_of_le_of_ne h0 (Ne.symm ht0)
      have ht1' : t < 1 := lt_of_le_of_ne h1 ht1
      have hsum : (1 - t) * (a.2 - c.2) + t * (b.2 - c.2) = 0 := by linarith
      have hPne : a.2 - c.2 ≠ 0 := by
        intro hP
        rw [hP, mul_zero, zero_add] at hsum
        have : b.2 - c.2 = 0 := by
          rcases mul_eq_zero.1 hsum with h | h
          · exact absurd h ht0
          · exact h
        exact hy (by linarith)
      have hneg : (a.2 - c.2) * (b.2 - c.2) < 0 := by
        have e : t * ((a.2 - c.2) * (b.2 - c.2)) = -((1 - t) * (a.2 - c.2) ^ 2) := by
          have : t * (b.2 - c.2) = -((1 - t) * (a.2 - c.2)) := by linarith
          calc t * ((a.2 - c.2) * (b.2 - c.2)) = (a.2 - c.2) * (t * (b.2 - c.2)) := by ring
            _ = -((1 - t) * (a.2 - c.2) ^ 2) := by rw [this]; ring
        have hp : 0 < (1 - t) * (a.2 - c.2) ^ 2 := by
          have : 0 < (a.2 - c.2) ^ 2 := by positivity
          exact mul_pos (by linarith) this
        by_contra hnn
        push Not at hnn
        have := mul_nonneg ht0'.le hnn
        linarith
      have hbne : b.2 - c.2 ≠ 0 := by
        intro h; rw [h, mul_zero] at hneg; exact lt_irrefl _ hneg
      refine key m hmball (by simp [hm]; intro h; exact hPne (by linarith))
        (by simp [hm]; intro h; exact hbne (by linarith))
        (H_opp (by simpa [hm] using hneg))
        (fun t h0 h1 h ↦ plin_rad_hub (by simp [hm]) (by simp [hm]; linarith)
          (fun h ↦ hPne (by linarith)) (fun h ↦ hbne (by linarith)) h0 h1 h)

end PiBase.DeletedRadius
