module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.HasClosedDiscreteSubsetOfSizeContinuum
public import PiBase.Properties.StronglyChoquetSpace
public import PiBase.Properties.HasCoarserSeparableMetrizableTopology
public import PiBase.Properties.GOSpace
public import PiBase.Properties.UltraparacompactSpace
public import PiBase.Properties.HasIsolatedPoint
public import PiBase.Properties.LocallyCountableSpace
public import PiBase.Properties.ProximalSpace
public import PiBase.Properties.CardinalityEqContinuum
public import PiBase.Properties.CechCompleteSpace
public import PiBase.Properties.CozeroComplementedSpace
public import PiBase.Properties.ScatteredSpace
public import PiBase.Spaces.MichaelLine
public import PiBase.Lemmas.RealDiscreteExtension

/-!
# Traits of `MichaelLine` (S000063)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.MichaelLine

/-- The set of irrationals. -/
abbrev D : Set ℝ := {x : ℝ | Irrational x}

example : MichaelLine = DiscExtReal D := rfl


/-- S000063 has P000051 false. -/
@[pibase_trait]
theorem not_scatteredSpace : ¬ScatteredSpace MichaelLine := by
  rintro ⟨h⟩
  replace h : ∀ S : Set (DiscExtReal D), S.Nonempty → ∃ x ∈ S, ∃ U, IsOpen U ∧ U ∩ S = {x} := h
  obtain ⟨x, hxS, U, hU, hUS⟩ := h (DiscExtReal.r ⁻¹' range ((↑) : ℚ → ℝ) : Set (DiscExtReal D))
    ⟨DiscExtReal.mk 0, 0, by simp⟩
  obtain ⟨q0, hq0⟩ := hxS
  have hxU : x ∈ U := by
    have : x ∈ U ∩ DiscExtReal.r ⁻¹' range ((↑) : ℚ → ℝ) := by rw [hUS]; rfl
    exact this.1
  have hxD : DiscExtReal.r x ∉ D := by
    rw [← hq0]; simp [D]
  obtain ⟨ε, hε, hsub⟩ := DiscExt.exists_closedBall_subset (D := D)
    (DiscExtReal.isOpen_image_r_iff.1 hU) ⟨x, hxU, rfl⟩ hxD
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show DiscExtReal.r x < DiscExtReal.r x + ε by linarith)
  obtain ⟨y, hy, hyq⟩ := hsub (show (q : ℝ) ∈ Metric.closedBall (DiscExtReal.r x) ε by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith)
  have : y ∈ U ∩ DiscExtReal.r ⁻¹' range ((↑) : ℚ → ℝ) := ⟨hy, q, hyq.symm⟩
  rw [hUS] at this
  have : (q : ℝ) = DiscExtReal.r x := by rw [← hyq, mem_singleton_iff.1 this]
  linarith

/-- S000063 has P000061 false. -/
@[pibase_trait]
theorem not_cozeroComplementedSpace : ¬CozeroComplementedSpace MichaelLine := by
  rintro ⟨h⟩
  replace h : ∀ f : C(DiscExtReal D, ℝ), ∃ g : C(DiscExtReal D, ℝ),
      Disjoint {x | f x ≠ 0} {x | g x ≠ 0} ∧ Dense ({x | f x ≠ 0} ∪ {x | g x ≠ 0}) := h
  let e : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  let a : ℕ → ℝ := fun n ↦ √2 + e n
  have ha : ∀ n, Irrational (a n) := fun n ↦ irrational_sqrt_two.add_ratCast _
  let term : ℕ → DiscExtReal D → ℝ := fun n x ↦
    (1 / 2 : ℝ) ^ n * ({y : DiscExtReal D | DiscExtReal.r y = a n}.indicator (fun _ ↦ (1 : ℝ)) x)
  have hterm : ∀ n, Continuous (term n) := by
    intro n
    refine continuous_const.mul (IsClopen.continuous_indicator ⟨?_, ?_⟩ continuous_const)
    · exact isClosed_singleton.preimage DiscExtReal.continuous_r
    · exact DiscExtReal.isOpen_preimage_r_iff.2 (DiscExt.isOpen_singleton (D := D) (ha n))
  have hsum : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) := summable_geometric_two
  have hbound : ∀ n x, ‖term n x‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro n x
    have h0 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
    by_cases hx : DiscExtReal.r x = a n <;> simp [term, hx, abs_of_nonneg h0]
  let f : C(DiscExtReal D, ℝ) := ⟨fun x ↦ ∑' n, term n x, continuous_tsum hterm hsum hbound⟩
  have hnn : ∀ n x, 0 ≤ term n x := fun n x ↦ by
    by_cases hx : DiscExtReal.r x = a n <;> simp [term, hx] <;> positivity
  have hsx : ∀ x, Summable (fun n ↦ term n x) := fun x ↦
    Summable.of_norm_bounded hsum (hbound · x)
  have hf : ∀ x, f x ≠ 0 ↔ ∃ n, DiscExtReal.r x = a n := by
    intro x
    constructor
    · intro hx
      by_contra hne
      push Not at hne
      apply hx
      show ∑' n, term n x = 0
      have : ∀ n, term n x = 0 := fun n ↦ by simp [term, hne n]
      simp [this]
    · rintro ⟨n, hn⟩ h0
      have h1 : term n x ≤ ∑' n, term n x := (hsx x).le_tsum n fun m _ ↦ hnn m x
      have h2 : term n x = (1 / 2) ^ n := by simp [term, hn]
      have : (∑' n, term n x) = 0 := h0
      have : (0 : ℝ) < (1 / 2) ^ n := by positivity
      linarith
  obtain ⟨g, hdisj, hdense⟩ := h f
  have hBo : IsOpen {x | g x ≠ 0} := isOpen_ne_fun g.continuous continuous_const
  have hBrat : ∀ y, g y ≠ 0 → DiscExtReal.r y ∈ D := by
    intro y hy
    by_contra hyD
    obtain ⟨ε, hε, hsub⟩ := DiscExt.exists_closedBall_subset (D := D)
      (DiscExtReal.isOpen_image_r_iff.1 hBo) ⟨y, hy, rfl⟩ hyD
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (show DiscExtReal.r y - √2 < DiscExtReal.r y - √2 + ε by linarith)
    obtain ⟨w, hw, hwr⟩ := hsub (show √2 + q ∈ Metric.closedBall (DiscExtReal.r y) ε by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith)
    have : f w ≠ 0 := (hf w).2 ⟨e.symm q, by simp [a, hwr]⟩
    exact Set.disjoint_left.1 hdisj this hw
  let C : ℕ → Set (DiscExtReal D) := fun k ↦ {x | 1 / ((k : ℝ) + 1) ≤ |g x|}
  have hCc : ∀ k, IsClosed (C k) := fun k ↦
    isClosed_le continuous_const (continuous_abs.comp g.continuous)
  have hCB : ∀ k x, x ∈ C k → g x ≠ 0 := by
    intro k x hx h0
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    simp only [C, mem_setOf_eq, h0, abs_zero] at hx
    linarith
  have hBC : ∀ x, g x ≠ 0 → ∃ k, x ∈ C k := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.2 hx)
    exact ⟨k, hk.le⟩
  have hcl : ∀ k, ∀ p : ℝ, p ∉ D → p ∉ closure (DiscExtReal.r '' C k) := by
    intro k p hp
    have hpC : DiscExtReal.mk (D := D) p ∉ C k := fun hc ↦ hp (hBrat _ (hCB k _ hc))
    obtain ⟨ε, hε, hsub⟩ := DiscExt.exists_closedBall_subset (D := D)
      (DiscExtReal.isOpen_image_r_iff.1 (hCc k).isOpen_compl) ⟨_, hpC, rfl⟩ hp
    intro hcp
    obtain ⟨b, ⟨w, hw, rfl⟩, hb⟩ := Metric.mem_closure_iff.1 hcp ε hε
    obtain ⟨w', hw', hw'w⟩ := hsub (Metric.mem_closedBall'.2 hb.le)
    exact hw' (DiscExtReal.r_injective hw'w ▸ hw)
  have hirr : ∀ y : ℝ, Irrational y → y ∈ range a ∪ ⋃ k, closure (DiscExtReal.r '' C k) := by
    intro y hy
    obtain ⟨z, hzy, hz⟩ := hdense.inter_open_nonempty {DiscExtReal.mk y}
      (DiscExtReal.isOpen_singleton (D := D) hy) ⟨_, rfl⟩
    have : z = DiscExtReal.mk y := hzy
    subst this
    rcases hz with hz | hz
    · obtain ⟨n, hn⟩ := (hf _).1 hz
      exact .inl ⟨n, hn.symm⟩
    · obtain ⟨k, hk⟩ := hBC _ hz
      exact .inr (mem_iUnion.2 ⟨k, subset_closure ⟨_, hk, rfl⟩⟩)
  have hQ : {x : ℝ | ¬ Irrational x} = (range a)ᶜ ∩ ⋂ k, (closure (DiscExtReal.r '' C k))ᶜ := by
    ext x
    constructor
    · intro hx
      refine ⟨fun ⟨n, hn⟩ ↦ hx (hn ▸ ha n), mem_iInter.2 fun k ↦ hcl k x hx⟩
    · rintro ⟨h1, h2⟩ hx
      rcases hirr x hx with h | h
      · exact h1 h
      · obtain ⟨k, hk⟩ := mem_iUnion.1 h
        exact mem_iInter.1 h2 k hk
  have hG : IsGδ {x : ℝ | ¬ Irrational x} := by
    rw [hQ]
    exact (countable_range a).isGδ_compl.inter
      (IsGδ.iInter_of_isOpen fun k ↦ isClosed_closure.isOpen_compl)
  have hd : Dense {x : ℝ | ¬ Irrational x} := by
    have : {x : ℝ | ¬ Irrational x} = range ((↑) : ℚ → ℝ) := by
      ext x; simp [Irrational]
    rw [this]; exact Rat.denseRange_cast
  have := (hd.inter_of_Gδ hG IsGδ.setOfPred_irrational dense_irrational).nonempty
  obtain ⟨x, hx1, hx2⟩ := this
  exact hx1 hx2

/-- S000063 has P000063 false. -/
@[pibase_trait]
theorem not_cechCompleteSpace : ¬CechCompleteSpace MichaelLine := by
  intro hc
  have hT : T35Space (DiscExtReal D) := hc.toT35Space
  have hG : IsGδ (range (stoneCechUnit : DiscExtReal D → StoneCech (DiscExtReal D))) :=
    hc.isGδ_range
  let A : Set (DiscExtReal D) := DiscExtReal.r ⁻¹' range ((↑) : ℚ → ℝ)
  have hAc : IsClosed A := by
    rw [← isOpen_compl_iff]
    refine DiscExtReal.isOpen_image_r_iff.2 (DiscExt.isOpen_of_subset (D := D) ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact fun ⟨q, hq⟩ ↦ hy ⟨q, hq⟩
  have hemb : IsEmbedding (stoneCechUnit : DiscExtReal D → StoneCech (DiscExtReal D)) :=
    isEmbedding_stoneCechUnit
  let ι : A → StoneCech (DiscExtReal D) := stoneCechUnit ∘ Subtype.val
  have hι : IsEmbedding ι := hemb.comp IsEmbedding.subtypeVal
  let Z : Set (StoneCech (DiscExtReal D)) := closure (range ι)
  have hZ : ∀ a : A, ι a ∈ Z := fun a ↦ subset_closure ⟨a, rfl⟩
  let s' : Set Z := Subtype.val ⁻¹' range (stoneCechUnit : DiscExtReal D → _)
  have : LocallyCompactSpace Z := isClosed_closure.locallyCompactSpace
  have hs' : BaireSpace s' :=
    (hG.preimage continuous_subtypeVal).baireSpace_of_t2Space_locallyCompactSpace
  let φ : A → s' := fun a ↦ ⟨⟨ι a, hZ a⟩, ⟨a.1, rfl⟩⟩
  have hφ : IsEmbedding φ := by
    refine IsEmbedding.of_comp (f := φ) (g := fun z : s' ↦ z.1.1) (by fun_prop)
      (by fun_prop) ?_
    exact hι
  have hφs : Function.Surjective φ := by
    rintro ⟨⟨z, hz⟩, ⟨x, hxz⟩⟩
    have hxz : stoneCechUnit x = z := hxz
    subst hxz
    have : x ∈ closure A := by
      rw [hemb.closure_eq_preimage_closure_image]
      refine closure_mono ?_ hz
      rintro _ ⟨y, rfl⟩; exact ⟨y.1, y.2, rfl⟩
    rw [hAc.closure_eq] at this
    exact ⟨⟨x, this⟩, rfl⟩
  have hBA : BaireSpace A := (hφ.toHomeomorphOfSurjective hφs).symm.baireSpace
  obtain ⟨hB⟩ := hBA
  have hcount : Countable A :=
    ((countable_range ((↑) : ℚ → ℝ)).preimage DiscExtReal.r_injective).to_subtype
  have hne : Nonempty A := ⟨⟨DiscExtReal.mk 0, 0, by simp⟩⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat A
  have hiso : ∀ a : A, ¬ IsOpen ({a} : Set A) := by
    intro a ha
    obtain ⟨U, hU, hUa⟩ := isOpen_induced_iff.1 ha
    obtain ⟨q0, hq0⟩ := a.2
    have hxU : a.1 ∈ U := by
      have : a ∈ (Subtype.val ⁻¹' U : Set A) := by rw [hUa]; rfl
      exact this
    have hxD : DiscExtReal.r a.1 ∉ D := by
      rw [← hq0]; simp [D]
    obtain ⟨ε, hε, hsub⟩ := DiscExt.exists_closedBall_subset (D := D)
      (DiscExtReal.isOpen_image_r_iff.1 hU) ⟨a.1, hxU, rfl⟩ hxD
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (show DiscExtReal.r a.1 < DiscExtReal.r a.1 + ε by linarith)
    obtain ⟨y, hy, hyq⟩ := hsub (show (q : ℝ) ∈ Metric.closedBall (DiscExtReal.r a.1) ε by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith)
    have hyA : y ∈ A := ⟨q, hyq.symm⟩
    have : (⟨y, hyA⟩ : A) ∈ (Subtype.val ⁻¹' U : Set A) := hy
    rw [hUa] at this
    have : (q : ℝ) = DiscExtReal.r a.1 := by
      rw [← hyq]; exact congrArg DiscExtReal.r (congrArg Subtype.val (mem_singleton_iff.1 this))
    linarith
  have hd := hB (fun n ↦ ({g n}ᶜ : Set A)) (fun n ↦ isClosed_singleton.isOpen_compl)
    (fun n ↦ dense_compl_singleton_iff_not_open.2 (hiso _))
  obtain ⟨x, hx⟩ := hd.nonempty
  obtain ⟨n, rfl⟩ := hg x
  exact mem_iInter.1 hx n rfl

/-- S000063 has P000065. -/
@[pibase_trait]
theorem cardinalityEqContinuum : CardinalityEqContinuum MichaelLine := by
  exact (⟨DiscExtReal.mk_eq⟩ : CardinalityEqContinuum (DiscExtReal D))

/-- S000063 has P000093 false. -/
@[pibase_trait]
theorem not_locallyCountableSpace : ¬LocallyCountableSpace MichaelLine := by
  rintro ⟨hB⟩
  obtain ⟨U, ⟨hUo, hUc⟩, hxU, -⟩ := hB.exists_subset_of_mem_open
    (a := (DiscExtReal.mk 0 : DiscExtReal D))
    (mem_univ _) isOpen_univ
  exact DiscExtReal.not_countable_of_isOpen (D := D) hUo hxU
    (show ¬ Irrational (0 : ℝ) by simp) hUc

/-- S000063 has P000139. -/
@[pibase_trait]
theorem hasIsolatedPoint : HasIsolatedPoint MichaelLine := by
  exact (⟨DiscExtReal.mk (√2), DiscExtReal.isOpen_singleton (D := D)
    (show Irrational (√2) from irrational_sqrt_two)⟩ : HasIsolatedPoint (DiscExtReal D))

/-- S000063 has P000146. -/
@[pibase_trait]
theorem ultraparacompactSpace : UltraparacompactSpace MichaelLine := by
  refine (⟨fun 𝒰 h𝒰 ↦ ?_⟩ : UltraparacompactSpace (DiscExtReal D))
  have h𝒰 : IsOpenSetCover (X := DiscExtReal D) 𝒰 := h𝒰
  have hcov : ∀ x : ℝ, ∃ U ∈ 𝒰, DiscExtReal.mk (D := D) x ∈ U := fun x ↦ by
    have := h𝒰.2 ▸ mem_univ (DiscExtReal.mk (D := D) x)
    obtain ⟨U, hU, hxU⟩ := this
    exact ⟨U, hU, hxU⟩
  choose U hU hxU using hcov
  obtain ⟨J, hJo, hJW, hJd, hJq⟩ := exists_disjoint_intervals
    (fun x ↦ DiscExtReal.r '' U x) (fun q ↦ by
    obtain ⟨ε, hε, h⟩ := DiscExt.exists_closedBall_subset (D := D)
      (DiscExtReal.isOpen_image_r_iff.1 (h𝒰.1 _ (hU q))) ⟨_, hxU q, rfl⟩
      (show ¬ Irrational (q : ℝ) from fun h ↦ h ⟨q, rfl⟩)
    exact ⟨ε, hε, h⟩)
  have hirr : ∀ y : ℝ, y ∉ ⋃ n, J n → Irrational y := fun y hy ⟨q, hq⟩ ↦ by
    obtain ⟨n, hn⟩ := hJq q
    exact hy (mem_iUnion.2 ⟨n, hq ▸ hn⟩)
  refine ⟨range (fun n ↦ (DiscExtReal.r ⁻¹' J n : Set (DiscExtReal D))) ∪
    {s | ∃ y : DiscExtReal D, DiscExtReal.r y ∉ ⋃ n, J n ∧ s = {y}}, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro s (⟨n, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact DiscExtReal.isOpen_preimage_r (hJo n)
    · exact DiscExtReal.isOpen_singleton (D := D) (hirr _ hy)
  · refine eq_univ_of_forall fun y ↦ ?_
    by_cases hy : DiscExtReal.r y ∈ ⋃ n, J n
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hy
      exact ⟨_, .inl ⟨n, rfl⟩, hn⟩
    · exact ⟨{y}, .inr ⟨y, hy, rfl⟩, rfl⟩
  · rintro s (⟨n, rfl⟩ | ⟨y, hy, rfl⟩)
    · obtain ⟨q, hq⟩ := hJW n
      refine ⟨U q, hU q, fun z hz ↦ ?_⟩
      obtain ⟨w, hw, hwz⟩ := hq hz
      exact DiscExtReal.r_injective hwz ▸ hw
    · exact ⟨U (DiscExtReal.r y), hU _, by simpa using hxU (DiscExtReal.r y)⟩
  · rintro s (⟨m, rfl⟩ | ⟨x, hx, rfl⟩) t (⟨n, rfl⟩ | ⟨y, hy, rfl⟩) hst
    · have hmn : m ≠ n := fun h ↦ hst (by rw [h])
      exact (hJd m n hmn).preimage _
    · rw [Function.onFun, id, id, Set.disjoint_singleton_right]
      exact fun h ↦ hy (mem_iUnion.2 ⟨m, h⟩)
    · rw [Function.onFun, id, id, Set.disjoint_singleton_left]
      exact fun h ↦ hx (mem_iUnion.2 ⟨n, h⟩)
    · rw [Function.onFun, id, id, Set.disjoint_singleton]
      exact fun h ↦ hst (by rw [h])

/-- S000063 has P000154. -/
@[pibase_trait]
theorem goSpace : GOSpace MichaelLine := by
  exact DiscExtReal.goSpace (D := D)

/-- S000063 has P000166. -/
@[pibase_trait]
theorem hasCoarserSeparableMetrizableTopology :
    HasCoarserSeparableMetrizableTopology MichaelLine := by
  exact DiscExtReal.hasCoarserSeparableMetrizableTopology (D := D)

/-- S000063 has P000206. -/
@[pibase_trait]
theorem stronglyChoquetSpace : StronglyChoquetSpace MichaelLine := by
  exact DiscExtReal.stronglyChoquetSpace (D := D)

/-- S000063 has P000227. -/
@[pibase_trait]
theorem hasClosedDiscreteSubsetOfSizeContinuum :
    HasClosedDiscreteSubsetOfSizeContinuum MichaelLine := by
  obtain ⟨L, hLc, hLi, hL⟩ := exists_isClosed_irrational_card_eq
  refine (⟨⟨(DiscExtReal.r ⁻¹' L : Set (DiscExtReal D)),
    DiscExtReal.isClosed_preimage_r hLc, ?_, ?_⟩⟩ :
    HasClosedDiscreteSubsetOfSizeContinuum (DiscExtReal D))
  · refine discreteTopology_iff_isOpen_singleton.2 fun a ↦ ?_
    have h1 : IsOpen ({a.1} : Set (DiscExtReal D)) :=
      DiscExtReal.isOpen_singleton (D := D) (hLi _ a.2)
    have : ({a} : Set (DiscExtReal.r ⁻¹' L : Set (DiscExtReal D))) = Subtype.val ⁻¹' {a.1} := by
      ext y; simp [Subtype.ext_iff]
    rw [this]
    exact h1.preimage continuous_subtypeVal
  · rw [← Cardinal.mk_image_eq (f := DiscExtReal.r) DiscExtReal.r_injective, image_preimage_eq _
      DiscExtReal.r_surjective, hL]

end PiBase.MichaelLine
