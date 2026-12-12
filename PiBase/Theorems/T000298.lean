module

public import Mathlib
public import PiBase.Properties.CountablyManySelfMaps

/-!
# T000298: Countably-many continuous self-maps ∧ Regular ⇒ Finite

Suppose `X` is infinite. Constant maps show that `X` is countable, so `X` is normal and, since
real-valued functions have countable range, has a base of clopen sets. We build an injection from
`Set ℕ` to `C(X, X)` in each of the following cases.
* Some inseparability class is infinite: permute points inside that class.
* `X` is not compact: then `X` has a partition into infinitely many nonempty clopen sets `Qₙ`, and
  we send `⋃ n ∈ T, Qₙ` to `a` and the rest to `b`.
* `X` is compact and some class `[z]` is not open: then `z` has a decreasing clopen neighborhood
  base `Wₙ` with infinitely many nonempty layers `Wₙ \ Wₙ₊₁`; we collapse the layers indexed by
  `T` to `z`.
* `X` is compact and every class is open: then there are finitely many classes, a contradiction.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Function

namespace PiBase

variable {X : Type*} [TopologicalSpace X]

private lemma exists_clopen_of_countable [Countable X] [RegularSpace X] {x : X} {U : Set X}
    (hU : IsOpen U) (hx : x ∈ U) : ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U := by
  have hsub : closure {x} ⊆ U := fun y hy ↦
    (specializes_iff_mem_closure.2 hy).symm.mem_open hU hx
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
    hU.isClosed_compl (disjoint_compl_right_iff_subset.2 hsub)
  obtain ⟨r, hr, hrf⟩ : ∃ r ∈ Ioo (0 : ℝ) 1, r ∉ range f := by
    by_contra! h
    have : (Ioo (0 : ℝ) 1).Countable := (countable_range f).mono h
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real zero_lt_one] at this
    exact Cardinal.aleph0_lt_continuum.not_ge this
  have heq : f ⁻¹' Iio r = f ⁻¹' Iic r := by
    ext y
    simp only [mem_preimage, mem_Iio, mem_Iic]
    exact ⟨le_of_lt, fun h ↦ h.lt_of_ne fun h' ↦ hrf ⟨y, h'⟩⟩
  refine ⟨f ⁻¹' Iio r, ⟨heq ▸ isClosed_Iic.preimage f.continuous,
    isOpen_Iio.preimage f.continuous⟩, ?_, fun y hy ↦ ?_⟩
  · simp only [mem_preimage, mem_Iio, hf0 (subset_closure rfl), Pi.zero_apply, hr.1]
  · by_contra hyU
    have : f y = 1 := hf1 hyU
    simp only [mem_preimage, mem_Iio, this] at hy
    exact absurd hr.2 (not_lt.2 hy.le)

/-- Maps moving points only inside an infinite set of pairwise inseparable points. -/
private lemma maps_of_inseparable (c : ℕ → X) (hcinj : Injective c)
    (hc : ∀ m n, Inseparable (c m) (c n)) : ∃ F : Set ℕ → C(X, X), Injective F := by
  classical
  let f : Set ℕ → X → X := fun T x ↦
    if x ∈ c '' T then c 0 else if x ∈ range c then c 1 else x
  have hsep : ∀ T x, Inseparable (f T x) x := by
    intro T x
    simp only [f]
    split_ifs with h1 h2
    · obtain ⟨m, -, rfl⟩ := h1; exact hc _ _
    · obtain ⟨m, rfl⟩ := h2; exact hc _ _
    · exact Inseparable.refl _
  refine ⟨fun T ↦ ⟨f T, continuous_def.2 fun s hs ↦ ?_⟩, fun T T' hTT' ↦ ?_⟩
  · convert hs using 1
    ext x
    exact (hsep T x).mem_open_iff hs
  ext m
  have := congrArg (fun F : C(X, X) ↦ F (c m)) hTT'
  have h01 : c 0 ≠ c 1 := fun h ↦ absurd (hcinj h) (by omega)
  simp only [ContinuousMap.coe_mk, f, hcinj.mem_set_image, mem_range_self, ite_true] at this
  by_cases h1 : m ∈ T <;> by_cases h2 : m ∈ T' <;> simp [h1, h2] at this ⊢
  · exact h01 this
  · exact h01 this.symm

/-- Two-valued maps from a partition into clopen sets with infinitely many nonempty pieces. -/
private lemma maps_of_partition (Q : ℕ → Set X) (hQo : ∀ n, IsOpen (Q n))
    (hQd : Pairwise (Disjoint on Q)) (hQc : ∀ x, ∃ n, x ∈ Q n) (g : ℕ → ℕ) (hg : Injective g)
    (hne : ∀ n, (Q (g n)).Nonempty) (a b : X) (hab : a ≠ b) :
    ∃ F : Set ℕ → C(X, X), Injective F := by
  classical
  have hiff : ∀ (T : Set ℕ) m y, y ∈ Q m → ((∃ n ∈ T, y ∈ Q (g n)) ↔ ∃ n ∈ T, g n = m) := by
    intro T m y hy
    refine ⟨fun ⟨n, hn, h⟩ ↦ ⟨n, hn, ?_⟩, fun ⟨n, hn, h⟩ ↦ ⟨n, hn, h ▸ hy⟩⟩
    by_contra hne'
    exact disjoint_left.1 (hQd hne') h hy
  let f : Set ℕ → X → X := fun T x ↦ if ∃ n ∈ T, x ∈ Q (g n) then a else b
  have hcont : ∀ T, Continuous (f T) := by
    intro T
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    obtain ⟨m, hm⟩ := hQc x
    refine (continuousAt_const (y := f T x)).congr
      (mem_of_superset ((hQo m).mem_nhds hm) fun y hy ↦ ?_)
    simp only [mem_ofPred_eq, f, hiff T m x hm, hiff T m y hy]
  refine ⟨fun T ↦ ⟨f T, hcont T⟩, fun T T' hTT' ↦ ?_⟩
  ext n
  obtain ⟨q, hq⟩ := hne n
  have := congrArg (fun F : C(X, X) ↦ F q) hTT'
  simp only [ContinuousMap.coe_mk, f, hiff _ _ q hq, hg.eq_iff, exists_eq_right] at this
  by_cases h1 : n ∈ T <;> by_cases h2 : n ∈ T' <;> simp [h1, h2] at this ⊢
  · exact hab this
  · exact hab this.symm

/-- Collapsing layers of a decreasing clopen neighborhood base at `z`. -/
private lemma maps_of_layers [R0Space X] (z : X) (W : ℕ → Set X) (hWo : ∀ n, IsOpen (W n))
    (hWc : ∀ n, IsClosed (W n)) (hW : Antitone W) (hz : ∀ n, z ∈ W n)
    (hbasis : ∀ V ∈ 𝓝 z, ∃ n, W n ⊆ V) (g : ℕ → ℕ) (hg : Injective g)
    (hne : ∀ n, (W (g n) \ W (g n + 1)).Nonempty) :
    ∃ F : Set ℕ → C(X, X), Injective F := by
  classical
  let D : ℕ → Set X := fun n ↦ W n \ W (n + 1)
  have hDo : ∀ n, IsOpen (D n) := fun n ↦ (hWo n).sdiff (hWc (n + 1))
  have hDd : Pairwise (Disjoint on D) := by
    have : ∀ k l, k < l → Disjoint (D k) (D l) := fun k l hkl ↦
      disjoint_left.2 fun y hk hl ↦ hk.2 (hW (show k + 1 ≤ l by omega) hl.1)
    intro k l hkl
    rcases lt_or_gt_of_ne hkl with h | h
    · exact this k l h
    · exact (this l k h).symm
  have hiff : ∀ (T : Set ℕ) m y, y ∈ D m → ((∃ n ∈ T, y ∈ D (g n)) ↔ ∃ n ∈ T, g n = m) := by
    intro T m y hy
    refine ⟨fun ⟨n, hn, h⟩ ↦ ⟨n, hn, ?_⟩, fun ⟨n, hn, h⟩ ↦ ⟨n, hn, h ▸ hy⟩⟩
    by_contra hne'
    exact disjoint_left.1 (hDd hne') h hy
  let f : Set ℕ → X → X := fun T x ↦ if ∃ n ∈ T, x ∈ D (g n) then z else x
  have hf : ∀ T x, f T x = z ∨ f T x = x := fun T x ↦ by
    simp only [f]; split_ifs <;> simp
  have hcont : ∀ T, Continuous (f T) := by
    intro T
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    by_cases hall : ∀ n, x ∈ W n
    · have hxz : Inseparable x z := (specializes_iff_forall_open.2 fun s hs hzs ↦
        let ⟨n, hn⟩ := hbasis s (hs.mem_nhds hzs); hn (hall n)).inseparable
      have hfx : f T x = x := by
        simp only [f, ite_eq_right_iff]
        rintro ⟨n, -, hn⟩
        exact absurd (hall _) hn.2
      rw [ContinuousAt, hfx, hxz.nhds_eq]
      intro V hV
      obtain ⟨n, hn⟩ := hbasis V hV
      refine mem_map.2 <| mem_of_superset ((hWo n).mem_nhds (hz n)) fun y hy ↦ ?_
      rcases hf T y with h | h <;> rw [mem_preimage, h]
      · exact mem_of_mem_nhds hV
      · exact hn hy
    · push Not at hall
      by_cases h0 : x ∈ W 0
      · have hex : ∃ n, x ∉ W n := hall
        set k := Nat.find hex with hk
        have hspec : x ∉ W k := Nat.find_spec hex
        have hk0 : k ≠ 0 := fun h ↦ (h ▸ hspec) h0
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have hxm : x ∈ D m := ⟨not_not.1 (Nat.find_min hex (by omega)),
          by rw [hm] at hspec; exact hspec⟩
        by_cases hT : ∃ n ∈ T, g n = m
        · refine (continuousAt_const (y := z)).congr
            (mem_of_superset ((hDo m).mem_nhds hxm) fun y hy ↦ ?_)
          simp only [mem_ofPred_eq, f, hiff T m y hy, hT, ite_true]
        · refine continuousAt_id.congr
            (mem_of_superset ((hDo m).mem_nhds hxm) fun y hy ↦ ?_)
          simp only [mem_ofPred_eq, f, hiff T m y hy, hT, ite_false, id]
      · refine continuousAt_id.congr
          (mem_of_superset ((hWc 0).isOpen_compl.mem_nhds h0) fun y hy ↦ ?_)
        have : ¬∃ n ∈ T, y ∈ D (g n) := fun ⟨n, _, hn⟩ ↦ hy (hW (Nat.zero_le _) hn.1)
        simp only [mem_ofPred_eq, f, this, ite_false, id]
  refine ⟨fun T ↦ ⟨f T, hcont T⟩, fun T T' hTT' ↦ ?_⟩
  ext n
  obtain ⟨q, hq⟩ := hne n
  have hqz : q ≠ z := fun h ↦ hq.2 (h ▸ hz _)
  have := congrArg (fun F : C(X, X) ↦ F q) hTT'
  simp only [ContinuousMap.coe_mk, f, hiff _ _ q hq, hg.eq_iff, exists_eq_right] at this
  by_cases h1 : n ∈ T <;> by_cases h2 : n ∈ T' <;> simp [h1, h2] at this ⊢
  · exact hqz this.symm
  · exact hqz this

/-- Countably-many continuous self-maps ∧ Regular ⇒ Finite -/
@[pibase topology T000298]
theorem finite_of_countablyManySelfMaps_of_regularSpace (X : Type*) [TopologicalSpace X]
    [CountablyManySelfMaps X] [RegularSpace X] :
    Finite X := by
  classical
  by_contra hfin
  have : Infinite X := not_finite_iff_infinite.1 hfin
  have := CountablyManySelfMaps.countable (X := X)
  have : Countable X := Injective.countable (f := fun x : X ↦ ContinuousMap.const X x)
    fun x y h ↦ by simpa using congrArg (fun f : C(X, X) ↦ f x) h
  suffices ∃ F : Set ℕ → C(X, X), Injective F by
    obtain ⟨F, hF⟩ := this
    have : Countable (Set ℕ) := hF.countable
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Set ℕ)
    exact cantor_injective f hf
  obtain ⟨e, he⟩ := exists_surjective_nat X
  -- an infinite inseparability class
  by_cases hcls : ∃ z : X, {y | Inseparable z y}.Infinite
  · obtain ⟨z, hz⟩ := hcls
    let c := hz.natEmbedding
    exact maps_of_inseparable (fun n ↦ (c n : X)) (Subtype.val_injective.comp c.injective)
      fun m n ↦ (c m).2.symm.trans (c n).2
  push Not at hcls
  by_cases hcpt : CompactSpace X
  · by_cases hopen : ∀ z : X, IsOpen {y | Inseparable z y}
    · obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun z : X ↦ {y | Inseparable z y})
        hopen fun x _ ↦ mem_iUnion.2 ⟨x, Inseparable.refl x⟩
      exact (infinite_univ ((t.finite_toSet.biUnion fun z _ ↦ (hcls z)).subset ht)).elim
    push Not at hopen
    obtain ⟨z, hz⟩ := hopen
    have hV : ∀ y : X, ∃ C, IsClopen C ∧ z ∈ C ∧ (¬Inseparable y z → y ∉ C) := by
      intro y
      by_cases hyz : Inseparable y z
      · exact ⟨univ, isClopen_univ, trivial, fun h ↦ absurd hyz h⟩
      · have : z ∈ (closure {y})ᶜ := fun h ↦
          hyz (specializes_iff_mem_closure.2 h).inseparable
        obtain ⟨C, hC, hzC, hCU⟩ := exists_clopen_of_countable isClosed_closure.isOpen_compl this
        exact ⟨C, hC, hzC, fun _ hyC ↦ hCU hyC (subset_closure rfl)⟩
    choose V hVc hzV hVy using hV
    let W : ℕ → Set X := fun n ↦ ⋂ k ∈ Finset.range (n + 1), V (e k)
    have hWo : ∀ n, IsOpen (W n) := fun n ↦ isOpen_biInter_finset fun k _ ↦ (hVc _).isOpen
    have hWc : ∀ n, IsClosed (W n) := fun n ↦ isClosed_biInter fun k _ ↦ (hVc _).isClosed
    have hW : Antitone W := fun m n hmn ↦ biInter_subset_biInter_left fun k hk ↦ by
      simp only [Finset.coe_range, mem_Iio] at hk ⊢; omega
    have hzW : ∀ n, z ∈ W n := fun n ↦ mem_iInter₂.2 fun k _ ↦ hzV _
    have hnotin : ∀ k, ¬Inseparable (e k) z → e k ∉ W k := fun k h hk ↦
      hVy _ h (mem_iInter₂.1 hk k (Finset.mem_range.2 (Nat.lt_succ_self k)))
    have hbasis : ∀ U ∈ 𝓝 z, ∃ n, W n ⊆ U := by
      intro U hU
      obtain ⟨O, hOU, hO, hzO⟩ := mem_nhds_iff.1 hU
      obtain ⟨n, hn⟩ := hO.isClosed_compl.isCompact.elim_directed_cover (fun n ↦ (W n)ᶜ)
        (fun n ↦ (hWc n).isOpen_compl) (fun y hy ↦ by
          obtain ⟨k, rfl⟩ := he y
          refine mem_iUnion.2 ⟨k, hnotin k fun h ↦ hy ?_⟩
          exact (h.mem_open_iff hO).2 hzO)
        (Monotone.directed_le fun m n hmn ↦ compl_subset_compl.2 (hW hmn))
      exact ⟨n, (compl_subset_compl.1 hn).trans hOU⟩
    have hinf : {n | (W n \ W (n + 1)).Nonempty}.Infinite := by
      refine infinite_of_forall_exists_gt fun a ↦ ?_
      have : ¬W (a + 1) ⊆ {y | Inseparable z y} := by
        intro h
        apply hz
        convert hWo (a + 1) using 1
        refine Subset.antisymm (fun y hy ↦ ?_) h
        exact (hy.symm.mem_open_iff (hWo _)).2 (hzW _)
      obtain ⟨y, hyW, hyz⟩ := not_subset.1 this
      obtain ⟨k, rfl⟩ := he y
      have hex : ∃ j, e k ∉ W j := ⟨k, hnotin k fun h ↦ hyz h.symm⟩
      set j := Nat.find hex
      have hja : a + 1 < j := by
        by_contra! h
        exact Nat.find_spec hex (hW h hyW)
      refine ⟨j - 1, ⟨e k, not_not.1 (Nat.find_min hex (by omega)), ?_⟩, by omega⟩
      rw [Nat.sub_add_cancel (by omega)]
      exact Nat.find_spec hex
    exact maps_of_layers z W hWo hWc hW hzW hbasis (fun n ↦ hinf.natEmbedding _ n)
      (Subtype.val_injective.comp (hinf.natEmbedding _).injective)
      fun n ↦ (hinf.natEmbedding _ n).2
  · have hnc : ¬IsCompact (univ : Set X) := fun h ↦ hcpt ⟨h⟩
    rw [isCompact_iff_finite_subcover] at hnc
    push Not at hnc
    obtain ⟨ι, U, hUo, hUc, hUf⟩ := hnc
    have hC : ∀ x : X, ∃ C, IsClopen C ∧ x ∈ C ∧ ∃ i, C ⊆ U i := by
      intro x
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hUc (mem_univ x))
      obtain ⟨C, hC, hxC, hCU⟩ := exists_clopen_of_countable (hUo i) hi
      exact ⟨C, hC, hxC, i, hCU⟩
    choose C hCc hxC i hCi using hC
    let Q : ℕ → Set X := fun n ↦ C (e n) \ ⋃ k ∈ Finset.range n, C (e k)
    have hQo : ∀ n, IsOpen (Q n) := fun n ↦
      (hCc _).isOpen.sdiff (isClosed_biUnion_finset fun k _ ↦ (hCc _).isClosed)
    have hQd : Pairwise (Disjoint on Q) := by
      have : ∀ k l, k < l → Disjoint (Q k) (Q l) := fun k l hkl ↦
        disjoint_left.2 fun y hk hl ↦ hl.2 (mem_biUnion (Finset.mem_range.2 hkl) hk.1)
      intro k l hkl
      rcases lt_or_gt_of_ne hkl with h | h
      · exact this k l h
      · exact (this l k h).symm
    have hQc : ∀ x, ∃ n, x ∈ Q n := by
      intro x
      have hex : ∃ k, x ∈ C (e k) := by
        obtain ⟨k, hk⟩ := he x
        exact ⟨k, hk ▸ hxC x⟩
      refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
      simp only [mem_iUnion, Finset.mem_range, not_exists]
      exact fun k hk ↦ Nat.find_min hex hk
    have hinf : {n | (Q n).Nonempty}.Infinite := by
      intro hfin'
      obtain ⟨N, hN⟩ := hfin'.bddAbove
      refine hUf (Finset.image (fun k ↦ i (e k)) (Finset.range (N + 1))) fun x _ ↦ ?_
      obtain ⟨n, hn⟩ := hQc x
      have : n ≤ N := hN ⟨x, hn⟩
      exact mem_biUnion (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
        (hCi _ hn.1)
    obtain ⟨a, b, hab⟩ := exists_pair_ne X
    exact maps_of_partition Q hQo hQd hQc (fun n ↦ hinf.natEmbedding _ n)
      (Subtype.val_injective.comp (hinf.natEmbedding _).injective)
      (fun n ↦ (hinf.natEmbedding _ n).2) a b hab

end PiBase
