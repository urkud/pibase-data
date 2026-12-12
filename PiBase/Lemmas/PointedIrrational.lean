module

public import Mathlib
public import PiBase.Lemmas.PointedExtension
public import PiBase.Lemmas.RealCountable
public import PiBase.Properties.StronglyChoquetSpace
public import PiBase.Properties.LocallyOrderableSpace
public import PiBase.Properties.OrderableSpace
public import PiBase.Lemmas.PointedExtension3
public import PiBase.Properties.CountablyMetacompactSpace

/-!
# Properties of the pointed extension of `ℝ` by the irrationals
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

namespace PtReal

/-- The set of irrational numbers. -/
abbrev Irr : Set ℝ := {x : ℝ | Irrational x}

/-- An enumeration of the rationals as reals. -/
noncomputable def qEnum : ℕ → ℝ := fun n ↦ (((Denumerable.eqv ℚ).symm n : ℚ) : ℝ)

lemma qEnum_injective : Function.Injective qEnum := fun _ _ h ↦
  (Denumerable.eqv ℚ).symm.injective (Rat.cast_injective h)

lemma not_mem_Irr_iff {y : ℝ} : y ∉ Irr ↔ ∃ n, qEnum n = y := by
  constructor
  · intro h
    have : y ∈ range ((↑) : ℚ → ℝ) := by simpa [Irrational] using h
    obtain ⟨q, rfl⟩ := this
    exact ⟨Denumerable.eqv ℚ q, by simp [qEnum]⟩
  · rintro ⟨n, rfl⟩ h
    exact h ⟨_, rfl⟩

lemma qEnum_not_mem (n : ℕ) : qEnum n ∉ Irr := not_mem_Irr_iff.2 ⟨n, rfl⟩

/-- Every set containing `D` is open. -/
lemma isOpen_of_preimage_D_subset {D : Set ℝ} {s : Set (PtReal D)} (hs : r ⁻¹' D ⊆ s) :
    IsOpen s := by
  rw [isOpen_iff']
  exact fun p _ ↦ ⟨univ, isOpen_univ, trivial, fun y hy ↦ hs hy.2⟩

lemma exists_radius (n : ℕ) (x x₀ : PtReal Irr) (U : Set (PtReal Irr)) (hU : IsOpen U)
    (hx : x ∈ U) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ (1 / 2) ^ n ∧ (x ≠ x₀ → ρ < dist (r x) (r x₀)) ∧
      (r x ≠ qEnum n → ρ < dist (r x) (qEnum n)) ∧
      ∀ y : ℝ, dist y (r x) ≤ ρ → y ∈ Irr → (mk y : PtReal Irr) ∈ U := by
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isOpen_of_mem_isOpen hU hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV _ hxV
  have h1 : ∃ a : ℝ, 0 < a ∧ (x ≠ x₀ → a < dist (r x) (r x₀)) := by
    by_cases h : x = x₀
    · exact ⟨1, one_pos, fun h' ↦ absurd h h'⟩
    · exact ⟨dist (r x) (r x₀) / 2, by
        have : r x ≠ r x₀ := fun h' ↦ h (r_injective h')
        have := dist_pos.2 this
        positivity, fun _ ↦ by
        have : r x ≠ r x₀ := fun h' ↦ h (r_injective h')
        have := dist_pos.2 this
        linarith⟩
  have h2 : ∃ b : ℝ, 0 < b ∧ (r x ≠ qEnum n → b < dist (r x) (qEnum n)) := by
    by_cases h : r x = qEnum n
    · exact ⟨1, one_pos, fun h' ↦ absurd h h'⟩
    · exact ⟨dist (r x) (qEnum n) / 2, by
        have := dist_pos.2 h
        positivity, fun _ ↦ by
        have := dist_pos.2 h
        linarith⟩
  obtain ⟨a, ha0, ha⟩ := h1
  obtain ⟨b, hb0, hb⟩ := h2
  have hpow : (0 : ℝ) < (1 / 2) ^ n := by positivity
  refine ⟨min (min a b) (min (ε / 2) ((1 / 2) ^ n)), by positivity,
    (min_le_right _ _).trans (min_le_right _ _), fun h ↦ ?_, fun h ↦ ?_, fun y hy hyD ↦ ?_⟩
  · exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (ha h)
  · exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (hb h)
  · refine hVU ⟨hball ?_, hyD⟩
    show dist y (r x) < ε
    have : min (min a b) (min (ε / 2) ((1 / 2) ^ n)) ≤ ε / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith

lemma stronglyChoquetSpace : StronglyChoquetSpace (PtReal Irr) := by
  classical
  let ρf : ℕ → PtReal Irr → Set (PtReal Irr) → PtReal Irr → ℝ := fun n x U x₀ ↦
    if hh : IsOpen U ∧ x ∈ U then Classical.choose (exists_radius n x x₀ U hh.1 hh.2) else 1
  have hρf : ∀ n x x₀ U, IsOpen U → x ∈ U → 0 < ρf n x U x₀ ∧ ρf n x U x₀ ≤ (1 / 2) ^ n ∧
      (x ≠ x₀ → ρf n x U x₀ < dist (r x) (r x₀)) ∧
      (r x ≠ qEnum n → ρf n x U x₀ < dist (r x) (qEnum n)) ∧
      ∀ y : ℝ, dist y (r x) ≤ ρf n x U x₀ → y ∈ Irr → (mk y : PtReal Irr) ∈ U := by
    intro n x x₀ U hU hx
    simp only [ρf, hU, hx, and_self, ↓reduceDIte]
    exact Classical.choose_spec (exists_radius n x x₀ U hU hx)
  let Sig : ℕ → PtReal Irr → Set (PtReal Irr) → PtReal Irr → Set (PtReal Irr) :=
    fun n x U x₀ ↦ U ∩ {p | dist (r p) (r x) < ρf n x U x₀} ∩ {p | r p ∈ Irr ∨ p = x₀ ∨ p = x}
  refine ⟨⟨fun n h ↦ Sig n (h (Fin.last n)).1 (h (Fin.last n)).2 (h 0).1, ?_, ?_⟩⟩
  · intro n h hU hx
    obtain ⟨h0, -⟩ := hρf n (h (Fin.last n)).1 (h 0).1 _ hU hx
    refine ⟨?_, ⟨⟨hx, ?_⟩, .inr (.inr rfl)⟩, fun p hp ↦ hp.1.1⟩
    · refine (hU.inter ?_).inter (isOpen_of_preimage_D_subset fun p hp ↦ .inl hp)
      exact (Metric.isOpen_ball (x := r (h (Fin.last n)).1)
        (ε := ρf n (h (Fin.last n)).1 (h (Fin.last n)).2 (h 0).1)).preimage continuous_r
    · simpa using h0
  · intro m hm hsub
    have hsub' : ∀ n, (m (n + 1)).2 ⊆
        Sig n (m n).1 (m n).2 (m 0).1 := fun n ↦ by
      simpa using hsub n
    set x : ℕ → PtReal Irr := fun n ↦ (m n).1 with hxdef
    set U : ℕ → Set (PtReal Irr) := fun n ↦ (m n).2 with hUdef
    have hUo : ∀ n, IsOpen (U n) := fun n ↦ (hm n).1
    have hxU : ∀ n, x n ∈ U n := fun n ↦ (hm n).2
    set ρ : ℕ → ℝ := fun n ↦ ρf n (x n) (U n) (x 0) with hρdef
    have hρ := fun n ↦ hρf n (x n) (x 0) (U n) (hUo n) (hxU n)
    have hanti : ∀ n k, n ≤ k → U k ⊆ U n := by
      intro n k hnk
      induction k, hnk using Nat.le_induction with
      | base => exact subset_rfl
      | succ k _ ih => exact ((hsub' k).trans fun p hp ↦ hp.1.1).trans ih
    have hclose : ∀ n k, n < k → dist (r (x k)) (r (x n)) < ρ n := by
      intro n k hnk
      exact (hsub' n (hanti (n + 1) k hnk (hxU k))).1.2
    have hD : ∀ n, r (x n) ∈ Irr ∨ x n = x 0 := by
      intro n
      induction n with
      | zero => exact .inr rfl
      | succ n ih =>
        rcases (hsub' n (hxU (n + 1))).2 with h | h | h
        · exact .inl h
        · exact .inr h
        · rw [h]; exact ih
    have hcauchy : CauchySeq fun n ↦ r (x n) := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨N, fun k hk ↦ ?_⟩
      rcases hk.eq_or_lt with rfl | hlt
      · simpa using hε
      · exact (hclose N k hlt).trans_le ((hρ N).2.1.trans hN.le)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hyball : ∀ n, dist y (r (x n)) ≤ ρ n := by
      intro n
      have : y ∈ Metric.closedBall (r (x n)) (ρ n) :=
        Metric.isClosed_closedBall.mem_of_tendsto hy
          (eventually_atTop.2 ⟨n + 1, fun k hk ↦ (hclose n k hk).le⟩)
      exact this
    by_cases hyD : y ∈ Irr
    · exact ⟨mk y, mem_iInter.2 fun n ↦ (hρ n).2.2.2.2 y (hyball n) hyD⟩
    · obtain ⟨n₀, hn₀⟩ := not_mem_Irr_iff.1 hyD
      have hy0 : y = r (x 0) := by
        have h1 : r (x n₀) = y := by
          by_contra hne
          have := (hρ n₀).2.2.2.1 (by rw [hn₀]; exact hne)
          rw [hn₀, dist_comm] at this
          linarith [hyball n₀]
        rcases hD n₀ with h | h
        · exact absurd (h1 ▸ h) hyD
        · rw [← h1, h]
      have hxx : ∀ n, x n = x 0 := by
        intro n
        by_contra hne
        have h1 := (hρ n).2.2.1 hne
        rw [← hy0, dist_comm] at h1
        linarith [hyball n]
      exact ⟨x 0, mem_iInter.2 fun n ↦ hxx n ▸ hxU n⟩

lemma secondCountableTopology : SecondCountableTopology (PtReal Irr) := by
  let B0 : Set (Set (PtReal Irr)) :=
    (range fun p : ℚ × ℚ ↦ r ⁻¹' (Ioo (p.1 : ℝ) p.2 ∩ Irr)) ∪
    (range fun p : ℚ × ℕ ↦ {y : PtReal Irr | r y = p.1 ∨
      (r y ∈ Ioo ((p.1 : ℝ) - 1 / ((p.2 : ℝ) + 1)) (p.1 + 1 / ((p.2 : ℝ) + 1)) ∧ r y ∈ Irr)})
  have hB0 : B0.Countable := (countable_range _).union (countable_range _)
  refine IsTopologicalBasis.secondCountableTopology
    (isTopologicalBasis_of_isOpen_of_nhds ?_ ?_) hB0
  · rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · rw [isOpen_iff']
      exact fun y hy ↦ ⟨Ioo (p.1 : ℝ) p.2, isOpen_Ioo, hy.1, fun z hz ↦ hz⟩
    · refine isOpen_basic _ isOpen_Ioo ?_
      have : (0 : ℝ) < 1 / ((p.2 : ℝ) + 1) := by positivity
      constructor <;> linarith
  · intro x s hxs hs
    obtain ⟨V, hV, hxV, hVs⟩ := exists_isOpen_of_mem_isOpen hs hxs
    by_cases hx : r x ∈ Irr
    · obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hV.mem_nhds hxV)
      obtain ⟨p, hp₁, hp₂⟩ := exists_rat_btwn hlu.1
      obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlu.2
      refine ⟨r ⁻¹' (Ioo (p : ℝ) q ∩ Irr), .inl ⟨(p, q), rfl⟩, ⟨⟨hp₂, hq₁⟩, hx⟩, ?_⟩
      exact fun y hy ↦ hVs ⟨hsub ⟨hp₁.trans hy.1.1, hy.1.2.trans hq₂⟩, hy.2⟩
    · have : r x ∈ range ((↑) : ℚ → ℝ) := by
        by_contra h
        exact hx h
      obtain ⟨q, hq⟩ := this
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV _ hxV
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      refine ⟨_, .inr ⟨(q, n), rfl⟩, .inl hq.symm, ?_⟩
      rintro y (h | ⟨hy1, hy2⟩)
      · have : y = x := r_injective (h.trans hq)
        rw [this]; exact hxs
      · refine hVs ⟨hball ?_, hy2⟩
        rw [Metric.mem_ball, Real.dist_eq, ← hq, abs_lt]
        constructor <;> linarith [hy1.1, hy1.2]

lemma isClosed_of_subset_compl {D : Set ℝ} {A : Set (PtReal D)} (hA : ∀ p ∈ A, r p ∉ D) :
    IsClosed A := by
  rw [← isOpen_compl_iff, isOpen_iff']
  intro p hp
  refine ⟨univ, isOpen_univ, trivial, fun y hy hyA ↦ hA y hyA hy.2⟩

lemma not_countablyMetacompactSpace : ¬CountablyMetacompactSpace (PtReal Irr) := by
  intro h
  let F : ℕ → Set (PtReal Irr) := fun n ↦ r ⁻¹' (qEnum '' Ioi n)
  have hFc : ∀ n, IsClosed (F n) := fun n ↦ by
    refine isClosed_of_subset_compl fun p hp ↦ ?_
    obtain ⟨i, -, hi⟩ := hp
    rw [← hi]; exact qEnum_not_mem i
  have hFanti : ∀ n k, n ≤ k → F k ⊆ F n := fun n k hnk p ⟨i, hi, hip⟩ ↦
    ⟨i, lt_of_le_of_lt hnk hi, hip⟩
  have hcov : IsOpenSetCover (range fun n ↦ (F n)ᶜ) := by
    refine ⟨?_, eq_univ_of_forall fun p ↦ ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact (hFc n).isOpen_compl
    · by_cases hp : r p ∈ Irr
      · exact ⟨_, ⟨0, rfl⟩, fun ⟨i, _, hi⟩ ↦ qEnum_not_mem i (hi ▸ hp)⟩
      · obtain ⟨j, hj⟩ := not_mem_Irr_iff.1 hp
        refine ⟨_, ⟨j, rfl⟩, fun ⟨i, hi, hip⟩ ↦ ?_⟩
        have := qEnum_injective (hip.trans hj.symm)
        have hi' : j < i := hi
        omega
  obtain ⟨𝒱, h𝒱, href, hpf⟩ := h.exists_refinement _ hcov (countable_range _)
  have hm : ∀ V ∈ 𝒱, ∃ n, V ⊆ (F n)ᶜ := fun V hV ↦ by
    obtain ⟨_, ⟨n, rfl⟩, hs⟩ := href V hV
    exact ⟨n, hs⟩
  choose! m hm using hm
  let G : ℕ → Set (PtReal Irr) := fun n ↦ ⋃₀ {V | V ∈ 𝒱 ∧ (V ∩ F n).Nonempty}
  have hGo : ∀ n, IsOpen (G n) := fun n ↦ isOpen_sUnion fun V hV ↦ h𝒱.1 V hV.1
  have hFG : ∀ n, F n ⊆ G n := by
    intro n p hp
    have : p ∈ ⋃₀ 𝒱 := h𝒱.2 ▸ mem_univ p
    obtain ⟨V, hV, hpV⟩ := this
    exact ⟨V, ⟨hV, ⟨p, hpV, hp⟩⟩, hpV⟩
  have hGm : ∀ n, ∀ V ∈ 𝒱, (V ∩ F n).Nonempty → n < m V := by
    rintro n V hV ⟨p, hpV, hpF⟩
    by_contra hle
    exact hm V hV hpV (hFanti _ _ (not_lt.1 hle) hpF)
  have hbaire : ∃ x : PtReal Irr, ∀ n, x ∈ G n := by
    have hW : ∀ n, ∃ W : Set ℝ, IsOpen W ∧ Dense W ∧ ∀ y ∈ W ∩ Irr, (mk y : PtReal Irr) ∈ G n := by
      intro n
      have hV : ∀ p ∈ F n, ∃ V, IsOpen V ∧ r p ∈ V ∧ r ⁻¹' (V ∩ Irr) ⊆ G n := fun p hp ↦
        exists_isOpen_of_mem_isOpen (hGo n) (hFG n hp)
      choose! V hVo hpV hVG using hV
      refine ⟨⋃ p ∈ F n, V p, isOpen_biUnion fun p hp ↦ hVo p hp, ?_, ?_⟩
      · rw [dense_iff_inter_open]
        intro O hO hne
        have hfin : (qEnum '' Iic n).Finite := (finite_Iic n).image _
        obtain ⟨y, hyO, hyN⟩ := exists_mem_isOpen_diff_of_countable hO hne hfin.countable
        have hO' : IsOpen (O \ (qEnum '' Iic n)) := hO.sdiff hfin.isClosed
        obtain ⟨a, ha⟩ := Rat.denseRange_cast.exists_mem_open hO' ⟨y, hyO, hyN⟩
        obtain ⟨j, hj⟩ := not_mem_Irr_iff.1 (show (a : ℝ) ∉ Irr from fun h' ↦ h' ⟨a, rfl⟩)
        have hjn : n < j := by
          by_contra hle
          exact ha.2 ⟨j, not_lt.1 hle, hj⟩
        refine ⟨a, ha.1, ?_⟩
        have hp : (mk (qEnum j) : PtReal Irr) ∈ F n := ⟨j, hjn, rfl⟩
        rw [mem_iUnion₂]
        exact ⟨_, hp, by rw [← hj] at *; exact hpV _ hp⟩
      · intro y hy
        obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy.1
        exact hVG p hp ⟨hyp, hy.2⟩
    choose W hWo hWd hWG using hW
    have hden : Dense ((⋂ n, W n) ∩ Irr) :=
      Dense.inter_of_Gδ (IsGδ.iInter_of_isOpen hWo) IsGδ.setOfPred_irrational
        (dense_iInter_of_isOpen_nat hWo hWd) dense_irrational
    obtain ⟨y, hy⟩ := hden.nonempty
    exact ⟨mk y, fun n ↦ hWG n y ⟨mem_iInter.1 hy.1 n, hy.2⟩⟩
  obtain ⟨x, hx⟩ := hbaire
  have hfin := (hpf x).image m
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨V, ⟨hV𝒱, hneV⟩, hxV⟩ := hx B
  have := hGm B V hV𝒱 hneV
  have := hB ⟨V, ⟨hV𝒱, hxV⟩, rfl⟩
  omega

lemma locallyOrderableSpace : LocallyOrderableSpace (PtReal Irr) := by
  refine ⟨fun p ↦ ⟨{q | r q = r p ∨ (r q ∈ univ ∧ r q ∈ Irr)},
    (isOpen_basic _ isOpen_univ trivial).mem_nhds (.inl rfl), ?_⟩⟩
  set U : Set (PtReal Irr) := {q | r q = r p ∨ (r q ∈ univ ∧ r q ∈ Irr)} with hU
  let ι : U → ℝ := fun u ↦ r u.1
  have hι : Function.Injective ι := fun a b h ↦ Subtype.ext (r_injective h)
  have hind : Topology.IsInducing ι := isInducing_nbhd p
  let _ : LinearOrder U := LinearOrder.lift' ι hι
  refine ⟨⟨inferInstance, ⟨?_⟩⟩⟩
  have hlt : ∀ a b : U, a < b ↔ ι a < ι b := fun a b ↦ Iff.rfl
  rw [hind.eq_induced]
  refine le_antisymm ?_ ?_
  · refine le_generateFrom ?_
    rintro _ ⟨a, rfl | rfl⟩
    · refine isOpen_induced_iff.2 ⟨Ioi (ι a), isOpen_Ioi, ?_⟩
      ext b; exact (hlt a b).symm
    · refine isOpen_induced_iff.2 ⟨Iio (ι a), isOpen_Iio, ?_⟩
      ext b; exact (hlt b a).symm
  · rw [OrderTopology.topology_eq_generate_intervals (α := ℝ)]
    show Preorder.topology U ≤ induced ι (generateFrom {s | ∃ a : ℝ, s = Ioi a ∨ s = Iio a})
    rw [induced_generateFrom_eq]
    refine le_generateFrom ?_
    rintro _ ⟨_, ⟨c, rfl | rfl⟩, rfl⟩
    · rw [@isOpen_iff_forall_mem_open _ (Preorder.topology U)]
      intro u hu
      obtain ⟨y, hy, hcy, hyu⟩ := dense_irrational.exists_between (show c < ι u from hu)
      let a : U := ⟨mk y, .inr ⟨trivial, hy⟩⟩
      refine ⟨Ioi a, fun b hb ↦ ?_, .basic _ ⟨a, .inl rfl⟩, hyu⟩
      exact hcy.trans ((hlt a b).1 hb)
    · rw [@isOpen_iff_forall_mem_open _ (Preorder.topology U)]
      intro u hu
      obtain ⟨y, hy, hyu, hyc⟩ := dense_irrational.exists_between (show ι u < c from hu)
      let a : U := ⟨mk y, .inr ⟨trivial, hy⟩⟩
      refine ⟨Iio a, fun b hb ↦ ?_, .basic _ ⟨a, .inr rfl⟩, hyu⟩
      exact ((hlt b a).1 hb).trans hyc

end PtReal

end PiBase
