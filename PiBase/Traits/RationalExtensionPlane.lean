module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.HasClosedDiscreteSubsetOfSizeContinuum
public import PiBase.Properties.HasCoarserSeparableMetrizableTopology
public import PiBase.Properties.HasSigmaLocallyFiniteKNetwork
public import PiBase.Properties.DevelopableSpace
public import PiBase.Properties.LocallyCountableSpace
public import PiBase.Properties.LocallyMetrizableSpace
public import PiBase.Properties.ScatteredSpace
public import PiBase.Properties.CountablyParacompactSpace
public import PiBase.Properties.PseudocompactSpace
public import PiBase.Properties.SemiregularSpace
public import PiBase.Spaces.RationalExtensionPlane
public import PiBase.Lemmas.OnePointMetrizable
public import PiBase.Lemmas.Developable

/-!
# Traits of `RationalExtensionPlane` (S000064)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.RationalExtensionPlane

/-- The set of points with rational coordinates. -/
abbrev D : Set (ℝ × ℝ) := {p | IsRatPt p}

/-- The underlying point of `ℝ × ℝ`. -/
def r : RationalExtensionPlane → ℝ × ℝ := WithTopology.ofTopology

/-- The point of the space with given coordinates. -/
def mk (x : ℝ × ℝ) : RationalExtensionPlane := WithTopology.toTopology _ x

@[simp] lemma r_mk (x : ℝ × ℝ) : r (mk x) = x := rfl
@[simp] lemma mk_r (x : RationalExtensionPlane) : mk (r x) = x := rfl

lemma r_injective : Function.Injective r := WithTopology.ofTopology_injective _
lemma r_surjective : Function.Surjective r := WithTopology.ofTopology_surjective _

lemma countable_D : D.Countable := by
  refine (countable_range (fun q : ℚ × ℚ ↦ (((q.1 : ℚ) : ℝ), ((q.2 : ℚ) : ℝ)))).mono ?_
  rintro ⟨a, b⟩ ⟨⟨q, rfl⟩, ⟨q', rfl⟩⟩
  exact ⟨(q, q'), rfl⟩

lemma dense_D : Dense D := by
  have : Dense (range (fun q : ℚ × ℚ ↦ (((q.1 : ℚ) : ℝ), ((q.2 : ℚ) : ℝ)))) :=
    (Rat.denseRange_cast.prodMap Rat.denseRange_cast)
  refine this.mono ?_
  rintro _ ⟨q, rfl⟩
  exact ⟨⟨q.1, rfl⟩, ⟨q.2, rfl⟩⟩

/-- The generating sets of the topology. -/
def gens : Set (Set (ℝ × ℝ)) :=
  {S | ∃ p : ℝ × ℝ, IsRatPt p ∧ S = {x : (ℝ × ℝ) | x = p}} ∪
    {S | ∃ (x : ℝ × ℝ) (V : Set (ℝ × ℝ)), IsOpen V ∧ x ∈ V ∧
      S = {y : (ℝ × ℝ) | y = x ∨ (y ∈ V ∧ IsRatPt y)}}

lemma isOpen_gen_iff {s : Set (ℝ × ℝ)} :
    IsOpen[generateFrom gens] s ↔
      ∀ x ∈ s, x ∈ D ∨ ∃ V, IsOpen V ∧ x ∈ V ∧ V ∩ D ⊆ s := by
  constructor
  · intro h
    change TopologicalSpace.GenerateOpen _ _ at h
    induction h with
    | basic s hs =>
      rintro x hx
      rcases hs with ⟨p, hp, rfl⟩ | ⟨x₀, V, hV, hx₀, rfl⟩
      · exact .inl (by have : x = p := hx; exact this ▸ hp)
      · rcases hx with hx | ⟨hxV, hxD⟩
        · exact .inr ⟨V, hV, hx ▸ hx₀, fun y hy ↦ .inr hy⟩
        · exact .inl hxD
    | univ => exact fun x _ ↦ .inr ⟨univ, isOpen_univ, trivial, subset_univ _⟩
    | inter s t _ _ ihs iht =>
      rintro x ⟨hxs, hxt⟩
      rcases ihs x hxs with h | ⟨V, hV, hxV, hVs⟩
      · exact .inl h
      rcases iht x hxt with h | ⟨W, hW, hxW, hWt⟩
      · exact .inl h
      exact .inr ⟨V ∩ W, hV.inter hW, ⟨hxV, hxW⟩,
        fun z hz ↦ ⟨hVs ⟨hz.1.1, hz.2⟩, hWt ⟨hz.1.2, hz.2⟩⟩⟩
    | sUnion s _ ih =>
      rintro x ⟨t, hts, hxt⟩
      rcases ih t hts x hxt with h | ⟨V, hV, hxV, hVt⟩
      · exact .inl h
      · exact .inr ⟨V, hV, hxV, fun z hz ↦ ⟨t, hts, hVt hz⟩⟩
  · intro h
    rw [@isOpen_iff_forall_mem_open]
    intro x hx
    rcases h x hx with h | ⟨V, hV, hxV, hVs⟩
    · refine ⟨{y | y = x}, fun y hy ↦ ?_, ?_, rfl⟩
      · have : y = x := hy
        exact this ▸ hx
      · exact .basic _ (.inl ⟨x, h, rfl⟩)
    · refine ⟨{y | y = x ∨ (y ∈ V ∧ IsRatPt y)}, ?_, ?_, .inl rfl⟩
      · rintro y (rfl | hy)
        · exact hx
        · exact hVs hy
      · exact .basic _ (.inr ⟨x, V, hV, hxV, rfl⟩)

lemma isOpen_iff {s : Set RationalExtensionPlane} :
    IsOpen s ↔ ∀ x ∈ s, r x ∈ D ∨ ∃ V, IsOpen V ∧ r x ∈ V ∧ r ⁻¹' (V ∩ D) ⊆ s := by
  rw [WithTopology.isOpen_iff]
  refine (isOpen_gen_iff (s := mk ⁻¹' s)).trans ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · obtain h | ⟨V, hV, hxV, hVs⟩ := h (r x) hx
    · exact .inl h
    · exact .inr ⟨V, hV, hxV, fun z hz ↦ hVs hz⟩
  · obtain h | ⟨V, hV, hxV, hVs⟩ := h (mk y) hy
    · exact .inl h
    · exact .inr ⟨V, hV, hxV, fun z hz ↦ hVs hz⟩

lemma not_isRatReal_sqrt_two : ¬ IsRatReal (√2) := by
  rintro ⟨q, hq⟩
  exact irrational_sqrt_two ⟨q, hq⟩

lemma not_mem_D_sqrt_two (t : ℝ) : (t, √2) ∉ D := fun h ↦ not_isRatReal_sqrt_two h.2

lemma isPreconnected_compl_D : IsPreconnected (Dᶜ : Set (ℝ × ℝ)) := by
  have h1 : 1 < Module.rank ℝ (ℝ × ℝ) := by
    have : Module.rank ℝ (ℝ × ℝ) = 2 := by simp [one_add_one_eq_two]
    rw [this]; norm_num
  exact (countable_D.isPathConnected_compl_of_one_lt_rank h1).isConnected.isPreconnected

lemma continuous_r : Continuous r := by
  rw [continuous_def]
  intro V hV
  rw [isOpen_iff]
  exact fun p hp ↦ .inr ⟨V, hV, hp, fun y hy ↦ hy.1⟩

lemma isOpen_singleton_of_mem {x : RationalExtensionPlane} (hx : r x ∈ D) : IsOpen {x} := by
  rw [isOpen_iff]
  rintro y rfl
  exact .inl hx

/-- `{x} ∪ (V ∩ D)` is open when `V` is open. -/
lemma isOpen_basic (x : RationalExtensionPlane) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hx : r x ∈ V) : IsOpen ({x} ∪ r ⁻¹' (V ∩ D)) := by
  rw [isOpen_iff]
  rintro y (rfl | hy)
  · exact .inr ⟨V, hV, hx, fun z hz ↦ .inr hz⟩
  · exact .inr ⟨V, hV, hy.1, fun z hz ↦ .inr hz⟩

lemma countable_preimage_r : (r ⁻¹' D : Set RationalExtensionPlane).Countable :=
  (countable_D.image mk).mono (fun y (hy : r y ∈ D) ↦ (⟨r y, hy, rfl⟩ : y ∈ mk '' D))

lemma isOpen_preimage_D : IsOpen (r ⁻¹' D : Set RationalExtensionPlane) := by
  rw [isOpen_iff]
  exact fun p hp ↦ .inl hp

instance : Countable D := countable_D.to_subtype

/-- An injective numbering of the points of `D`. -/
noncomputable def w : D → ℕ := Classical.choose (exists_injective_nat D)

lemma w_injective : Function.Injective w :=
  Classical.choose_spec (exists_injective_nat D)

/-- The finite set of the first `n` points of `D`. -/
def E (n : ℕ) : Set (ℝ × ℝ) := {p | ∃ h : p ∈ D, w ⟨p, h⟩ < n}

lemma finite_E (n : ℕ) : (E n).Finite := by
  refine (((finite_Iio n).preimage w_injective.injOn).image Subtype.val).subset ?_
  rintro p ⟨h, hp⟩
  exact ⟨⟨p, h⟩, hp, rfl⟩

lemma exists_mem_E {p : ℝ × ℝ} (hp : p ∈ D) : ∃ n, p ∈ E n :=
  ⟨w ⟨p, hp⟩ + 1, hp, Nat.lt_succ_self _⟩

lemma mem_E_mono {p : ℝ × ℝ} {m n : ℕ} (h : m ≤ n) (hp : p ∈ E m) : p ∈ E n :=
  ⟨hp.1, lt_of_lt_of_le hp.2 h⟩

/-- The neighborhood of `x` used in the development. -/
def Un (n : ℕ) (x : RationalExtensionPlane) : Set RationalExtensionPlane :=
  {z | z = x ∨ (r x ∉ D ∧ r z ∈ (Metric.ball (r x) (1 / (n + 1)) \ E n) ∩ D)}

lemma Un_of_mem {n : ℕ} {x : RationalExtensionPlane} (h : r x ∈ D) : Un n x = {x} := by
  ext z
  simp [Un, h]

lemma Un_of_not_mem {n : ℕ} {x : RationalExtensionPlane} (h : r x ∉ D) :
    Un n x = {x} ∪ r ⁻¹' ((Metric.ball (r x) (1 / (n + 1)) \ E n) ∩ D) := by
  ext z
  simp [Un, h]

/-- The singletons of the points outside `D`. -/
def kV0 : Set (Set RationalExtensionPlane) := {s | ∃ x, r x ∉ D ∧ s = {x}}

/-- A countable part of the `k`-network. -/
def kC : Set (Set RationalExtensionPlane) :=
  {s | ∃ x, r x ∈ D ∧ s = {x}} ∪ {s | ∃ B ∈ countableBasis (ℝ × ℝ), s = r ⁻¹' (B ∩ D)}

lemma countable_kC : kC.Countable := by
  refine Set.Countable.union ?_ ?_
  · refine (countable_preimage_r.image (fun x ↦ ({x} : Set RationalExtensionPlane))).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · refine ((countable_countableBasis (ℝ × ℝ)).image (fun B ↦ r ⁻¹' (B ∩ D))).mono ?_
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨B, hB, rfl⟩

lemma kC_nonempty : kC.Nonempty :=
  ⟨{mk (0, 0)}, .inl ⟨mk (0, 0), ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩, rfl⟩⟩

lemma locallyFinite_kV0 : IsLocallyFiniteFamily kV0 := by
  intro z
  have hU : IsOpen ({z} ∪ r ⁻¹' (univ ∩ D) : Set RationalExtensionPlane) :=
    isOpen_basic z isOpen_univ (mem_univ _)
  refine ⟨_, hU.mem_nhds (.inl rfl), Set.Subsingleton.finite ?_⟩
  have key : ∀ i : kV0, (((i : Set RationalExtensionPlane) ∩
      ({z} ∪ r ⁻¹' (univ ∩ D))).Nonempty) → (i : Set RationalExtensionPlane) = {z} := by
    rintro ⟨s, y, hy, rfl⟩ ⟨p, hp, hpt⟩
    rw [mem_singleton_iff] at hp
    subst hp
    rcases hpt with h | h
    · have h' : p = z := h
      show ({p} : Set RationalExtensionPlane) = {z}
      rw [h']
    · exact absurd h.2 hy
  intro i hi j hj
  exact Subtype.ext ((key i hi).trans (key j hj).symm)

lemma exists_kNet_local {U : Set RationalExtensionPlane} (hU : IsOpen U)
    {x : RationalExtensionPlane}
    (hx : x ∈ U) : ∃ 𝒜 : Set (Set RationalExtensionPlane), 𝒜 ⊆ kV0 ∪ kC ∧ 𝒜.Finite ∧
      x ∈ ⋃₀ 𝒜 ∧ IsOpen (⋃₀ 𝒜) ∧ ⋃₀ 𝒜 ⊆ U := by
  by_cases hxD : r x ∈ D
  · refine ⟨{{x}}, ?_, finite_singleton _, ⟨{x}, rfl, rfl⟩, ?_, ?_⟩
    · rintro _ rfl
      exact .inr (.inl ⟨x, hxD, rfl⟩)
    · simpa using isOpen_singleton_of_mem hxD
    · simpa using hx
  · obtain h | ⟨V, hV, hxV, hVU⟩ := isOpen_iff.1 hU x hx
    · exact absurd h hxD
    obtain ⟨B, hB, hxB, hBV⟩ := (isBasis_countableBasis (ℝ × ℝ)).exists_subset_of_mem_open hxV hV
    have hBo : IsOpen B := (isBasis_countableBasis (ℝ × ℝ)).isOpen hB
    have hunion : ⋃₀ ({{x}, r ⁻¹' (B ∩ D)} : Set (Set RationalExtensionPlane)) =
        {x} ∪ r ⁻¹' (B ∩ D) := by simp
    refine ⟨{{x}, r ⁻¹' (B ∩ D)}, ?_, by simp, ?_, ?_, ?_⟩
    · rintro _ (rfl | rfl)
      · exact .inl ⟨x, hxD, rfl⟩
      · exact .inr (.inr ⟨B, hB, rfl⟩)
    · rw [hunion]; exact .inl rfl
    · rw [hunion]; exact isOpen_basic x hBo hxB
    · rw [hunion]
      rintro z (rfl | hz)
      · exact hx
      · exact hVU ⟨hBV hz.1, hz.2⟩

/-- S000064 has P000010 false. -/
@[pibase_trait]
theorem not_semiregularSpace : ¬SemiregularSpace RationalExtensionPlane := by
  rintro ⟨⟨B, hB, hreg⟩⟩
  have hU : IsOpen ({mk (0, √2)} ∪ r ⁻¹' (univ ∩ D) : Set RationalExtensionPlane) :=
    isOpen_basic _ isOpen_univ (mem_univ _)
  obtain ⟨W, hWB, hpW, hWU⟩ := hB.exists_subset_of_mem_open (Or.inl rfl) hU
  have hWo := hB.isOpen hWB
  rcases isOpen_iff.1 hWo _ hpW with h | ⟨V, hV, hpV, hVW⟩
  · exact not_mem_D_sqrt_two 0 h
  have key : r ⁻¹' V ⊆ closure W := by
    intro z hz
    rw [mem_closure_iff]
    intro o ho hzo
    rcases isOpen_iff.1 ho z hzo with h | ⟨V', hV', hzV', hV'o⟩
    · exact ⟨z, hzo, hVW ⟨hz, h⟩⟩
    · obtain ⟨d, hd, hdD⟩ := dense_D.inter_open_nonempty (V ∩ V') (hV.inter hV') ⟨r z, hz, hzV'⟩
      exact ⟨mk d, hV'o ⟨hd.2, hdD⟩, hVW ⟨hd.1, hdD⟩⟩
  have h2 : r ⁻¹' V ⊆ interior (closure W) := interior_maximal key (hV.preimage continuous_r)
  rw [hreg W hWB] at h2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV _ hpV
  have hmem : mk (ε / 2, √2) ∈ W := by
    refine h2 (hball ?_)
    simp [Prod.dist_eq, abs_of_pos hε]
    linarith
  rcases hWU hmem with h | h
  · have := congrArg (fun z ↦ (r z).1) h
    simp at this
    linarith
  · exact not_mem_D_sqrt_two _ h.2


/-- S000064 has P000022 false. -/
@[pibase_trait]
theorem not_pseudocompactSpace : ¬PseudocompactSpace RationalExtensionPlane := by
  intro h
  obtain ⟨C, hC⟩ := h.bounded ⟨fun x ↦ (r x).1, continuous_fst.comp continuous_r⟩
  have := hC (mk (|C| + 1, 0))
  simp only [ContinuousMap.coe_mk, r_mk] at this
  have h1 := le_abs_self C
  have h2 := abs_nonneg C
  have h3 : |C| + 1 ≤ |(|C| + 1)| := le_abs_self _
  linarith


/-- S000064 has P000026. -/
@[pibase_trait]
theorem separableSpace : TopologicalSpace.SeparableSpace RationalExtensionPlane := by
  refine ⟨⟨r ⁻¹' D, ?_, ?_⟩⟩
  · exact countable_preimage_r
  · rw [dense_iff_inter_open]
    rintro U hU ⟨x, hx⟩
    rcases isOpen_iff.1 hU x hx with h | ⟨V, hV, hxV, hVU⟩
    · exact ⟨x, hx, h⟩
    · obtain ⟨d, hdV, hdD⟩ := dense_D.inter_open_nonempty V hV ⟨r x, hxV⟩
      exact ⟨mk d, hVU ⟨hdV, hdD⟩, hdD⟩


/-- S000064 has P000032 false. -/
@[pibase_trait]
theorem not_countablyParacompactSpace : ¬CountablyParacompactSpace RationalExtensionPlane := by
  intro h
  let p : ℚ → RationalExtensionPlane := fun q ↦ mk ((q : ℝ), √2)
  have hpD : ∀ q, r (p q) ∉ D := fun q h' ↦ not_isRatReal_sqrt_two h'.2
  have hpinj : Function.Injective p := fun q q' hqq ↦ by
    have h1 : (q : ℝ) = q' := congrArg (fun z ↦ (r z).1) hqq
    exact_mod_cast h1
  obtain ⟨M, hMdef⟩ : ∃ M : Set RationalExtensionPlane, M = {z | ∀ q : ℚ, z ≠ p q} := ⟨_, rfl⟩
  have hMmem : ∀ z, z ∈ M ↔ ∀ q : ℚ, z ≠ p q := fun z ↦ by rw [hMdef]; rfl
  have hM : IsOpen M := by
    rw [isOpen_iff]
    intro z hz
    by_cases hzD : r z ∈ D
    · exact .inl hzD
    · refine .inr ⟨univ, isOpen_univ, trivial, ?_⟩
      intro y hy
      rw [hMmem]
      intro q hyq
      exact hpD q (hyq ▸ hy.2)
  let 𝒰 : Set (Set RationalExtensionPlane) :=
    {M} ∪ range (fun q : ℚ ↦ {p q} ∪ r ⁻¹' (univ ∩ D))
  have h𝒰 : IsOpenSetCover 𝒰 := by
    refine ⟨?_, eq_univ_of_forall fun z ↦ ?_⟩
    · rintro U (rfl | ⟨q, rfl⟩)
      · exact hM
      · exact isOpen_basic (p q) isOpen_univ (mem_univ _)
    · by_cases hz : ∃ q, z = p q
      · obtain ⟨q, rfl⟩ := hz
        exact ⟨_, .inr ⟨q, rfl⟩, .inl rfl⟩
      · push Not at hz
        exact ⟨M, .inl rfl, (hMmem z).2 hz⟩
  have hc : 𝒰.Countable := (countable_singleton M).union (countable_range _)
  obtain ⟨𝒱, h𝒱, href, hlf⟩ := h.exists_refinement 𝒰 h𝒰 hc
  have hex : ∀ q, ∃ V ∈ 𝒱, p q ∈ V := fun q ↦ by
    have := h𝒱.2 ▸ mem_univ (p q)
    exact this
  choose V hV hpV using hex
  have hVsub : ∀ q, V q ⊆ {p q} ∪ r ⁻¹' (univ ∩ D) := by
    intro q
    obtain ⟨U, hU, hVU⟩ := href _ (hV q)
    rcases hU with rfl | ⟨q', rfl⟩
    · exact absurd rfl (((hMmem _).1 (hVU (hpV q))) q)
    · have hpU := hVU (hpV q)
      rcases hpU with hpU | hpU
      · have : q = q' := hpinj hpU
        subst this
        exact hVU
      · exact absurd hpU.2 (hpD q)
  have hVinj : ∀ q q', V q = V q' → q = q' := by
    intro q q' hqq
    rcases hVsub q' (hqq ▸ hpV q) with h1 | h1
    · exact hpinj h1
    · exact absurd h1.2 (hpD q)
  obtain ⟨t, ht, hfin⟩ := hlf (p 0)
  obtain ⟨O, hOt, hO, hxO⟩ := mem_nhds_iff.1 ht
  rcases isOpen_iff.1 hO _ hxO with hD | ⟨W, hW, hxW, hWO⟩
  · exact hpD 0 hD
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW _ hxW
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  let q : ℕ → ℚ := fun n ↦ 1 / (((n + N : ℕ) : ℚ) + 1)
  have hq : ∀ n, ((q n : ℚ) : ℝ) = 1 / (((n + N : ℕ) : ℝ) + 1) := by
    intro n; simp [q]
  have hmeet : ∀ n : ℕ, ((V (q n) : Set RationalExtensionPlane) ∩ t).Nonempty := by
    intro n
    have hlt : ((q n : ℚ) : ℝ) < ε := by
      refine lt_of_le_of_lt ?_ hN
      rw [hq]
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hd : dist (r (p (q n))) (r (p 0)) < ε := by
      simp only [p, r_mk, Prod.dist_eq, Real.dist_eq, Rat.cast_zero, sub_zero, sub_self, abs_zero]
      rw [max_lt_iff]
      exact ⟨by rwa [abs_of_nonneg (by rw [hq]; positivity)], hε⟩
    have hpq : r (p (q n)) ∈ W := hball (Metric.mem_ball.2 hd)
    have hVo : IsOpen (V (q n)) := h𝒱.1 _ (hV (q n))
    rcases isOpen_iff.1 hVo _ (hpV (q n)) with hD | ⟨V', hV', hxV', hVV'⟩
    · exact absurd hD (hpD _)
    obtain ⟨d, hd, hdD⟩ := dense_D.inter_open_nonempty (W ∩ V') (hW.inter hV')
      ⟨r (p (q n)), hpq, hxV'⟩
    exact ⟨mk d, hVV' ⟨hd.2, hdD⟩, hOt (hWO ⟨hd.1, hdD⟩)⟩
  have hqinj : Function.Injective q := by
    intro n m hnm
    simp only [q, one_div, inv_inj] at hnm
    norm_cast at hnm
    omega
  have hinf : Set.Infinite {i : 𝒱 | ((i : Set RationalExtensionPlane) ∩ t).Nonempty} := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ (⟨V (q n), hV (q n)⟩ : 𝒱)) ?_ ?_
    · intro n m hnm
      exact hqinj (hVinj _ _ (congrArg Subtype.val hnm))
    · intro n; exact hmeet n
  exact hinf hfin


/-- S000064 has P000048 false. -/
@[pibase_trait]
theorem not_totallySeparatedSpace : ¬TotallySeparatedSpace RationalExtensionPlane := by
  intro h
  have hne : (mk (0, √2) : RationalExtensionPlane) ≠ mk (1, √2) := by
    intro h'
    have := congrArg r h'
    simp at this
  obtain ⟨u, v, hu, hv, hxu, hyv, hcov, hdisj⟩ :=
    h.isTotallySeparated_univ (mem_univ _) (mem_univ _) hne
  let Eu : Set (ℝ × ℝ) := {z | ∃ W, IsOpen W ∧ z ∈ W ∧ r ⁻¹' (W ∩ D) ⊆ u}
  let Ev : Set (ℝ × ℝ) := {z | ∃ W, IsOpen W ∧ z ∈ W ∧ r ⁻¹' (W ∩ D) ⊆ v}
  have hEo : ∀ {w : Set RationalExtensionPlane}, IsOpen {z : ℝ × ℝ | ∃ W, IsOpen W ∧ z ∈ W ∧
      r ⁻¹' (W ∩ D) ⊆ w} := by
    intro w
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨W, hW, hzW, hWw⟩
    exact ⟨W, fun y hy ↦ ⟨W, hW, hy, hWw⟩, hW, hzW⟩
  have hdisj' : Eu ∩ Ev = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro z ⟨⟨W, hW, hzW, hWu⟩, ⟨W', hW', hzW', hWv⟩⟩
    obtain ⟨d, hd, hdD⟩ := dense_D.inter_open_nonempty (W ∩ W') (hW.inter hW') ⟨z, hzW, hzW'⟩
    exact disjoint_left.1 hdisj (hWu (show mk d ∈ r ⁻¹' (W ∩ D) from ⟨hd.1, hdD⟩))
      (hWv (show mk d ∈ r ⁻¹' (W' ∩ D) from ⟨hd.2, hdD⟩))
  have hcov' : (Dᶜ : Set (ℝ × ℝ)) ⊆ Eu ∪ Ev := by
    intro z hz
    rcases hcov (mem_univ (mk z)) with hzu | hzv
    · left
      rcases isOpen_iff.1 hu _ hzu with h | ⟨V, hV, hzV, hVu⟩
      · exact absurd h hz
      · exact ⟨V, hV, hzV, hVu⟩
    · right
      rcases isOpen_iff.1 hv _ hzv with h | ⟨V, hV, hzV, hVv⟩
      · exact absurd h hz
      · exact ⟨V, hV, hzV, hVv⟩
  have hx : (0, √2) ∈ Eu := by
    rcases isOpen_iff.1 hu _ hxu with h | ⟨V, hV, hzV, hVu⟩
    · exact absurd h (not_mem_D_sqrt_two 0)
    · exact ⟨V, hV, hzV, hVu⟩
  have hy : (1, √2) ∈ Ev := by
    rcases isOpen_iff.1 hv _ hyv with h | ⟨V, hV, hzV, hVv⟩
    · exact absurd h (not_mem_D_sqrt_two 1)
    · exact ⟨V, hV, hzV, hVv⟩
  obtain ⟨z, -, hz⟩ := isPreconnected_compl_D Eu Ev hEo hEo hcov'
    ⟨_, not_mem_D_sqrt_two 0, hx⟩ ⟨_, not_mem_D_sqrt_two 1, hy⟩
  exact (eq_empty_iff_forall_notMem.1 hdisj') z hz


/-- S000064 has P000051. -/
@[pibase_trait]
theorem scatteredSpace : ScatteredSpace RationalExtensionPlane := by
  refine ⟨fun S ⟨x, hx⟩ ↦ ?_⟩
  by_cases h : ∃ y ∈ S, r y ∈ D
  · obtain ⟨y, hy, hyD⟩ := h
    refine ⟨y, hy, {y}, isOpen_singleton_of_mem hyD, ?_⟩
    ext z
    simp only [mem_inter_iff, mem_singleton_iff, and_iff_left_iff_imp]
    rintro rfl; exact hy
  · push Not at h
    refine ⟨x, hx, {x} ∪ r ⁻¹' D, ?_, ?_⟩
    · simpa using isOpen_basic x isOpen_univ (mem_univ _)
    · ext z
      simp only [mem_inter_iff, mem_union, mem_singleton_iff, mem_preimage, mem_ofPred_eq]
      constructor
      · rintro ⟨rfl | hz, hzS⟩
        · rfl
        · exact absurd hz (h z hzS)
      · rintro rfl; exact ⟨.inl rfl, hx⟩


/-- S000064 has P000082. -/
@[pibase_trait]
theorem locallyMetrizableSpace : LocallyMetrizableSpace RationalExtensionPlane := by
  refine ⟨fun x ↦ ?_⟩
  by_cases hx : r x ∈ D
  · exact ⟨{x}, (isOpen_singleton_of_mem hx).mem_nhds rfl, inferInstance⟩
  have hU : IsOpen ({x} ∪ r ⁻¹' (univ ∩ D) : Set RationalExtensionPlane) :=
    isOpen_basic x isOpen_univ (mem_univ _)
  refine ⟨_, hU.mem_nhds (.inl rfl), ?_⟩
  refine metrizableSpace_of_isolated_of_basis
    (⟨x, .inl rfl⟩ : ↥({x} ∪ r ⁻¹' (univ ∩ D) : Set RationalExtensionPlane))
    (fun a ↦ dist (r a.1) (r x)) (fun a ↦ dist_nonneg) ?_ ?_ ?_ ?_
  · intro a
    rw [dist_eq_zero]
    constructor
    · intro h
      exact Subtype.ext (r_injective h)
    · intro h
      rw [h]
  · intro a ha
    rcases a.2 with h | h
    · exact absurd (Subtype.ext (show a.1 = x from h)) ha
    · rw [isOpen_induced_iff]
      refine ⟨{a.1}, isOpen_singleton_of_mem h.2, ?_⟩
      ext b
      simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ h ▸ rfl⟩
  · intro ε hε
    exact isOpen_Iio.preimage ((continuous_r.comp continuous_subtypeVal).dist continuous_const)
  · intro s hs hx0
    rw [isOpen_induced_iff] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    rcases isOpen_iff.1 ht x hx0 with h | ⟨V, hV, hxV, hVt⟩
    · exact absurd h hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV _ hxV
    refine ⟨ε, hε, fun z hz ↦ ?_⟩
    rcases z.2 with h | h
    · rw [mem_preimage, h]; exact hx0
    · have hz' : dist (r z.1) (r x) < ε := hz
      exact hVt ⟨hball (by simpa [Metric.mem_ball] using hz'), h.2⟩


/-- S000064 has P000093. -/
@[pibase_trait]
theorem locallyCountableSpace : LocallyCountableSpace RationalExtensionPlane := by
  refine ⟨isTopologicalBasis_of_isOpen_of_nhds (fun U hU ↦ hU.1) fun a U ha hU ↦ ?_⟩
  rcases isOpen_iff.1 hU a ha with h | ⟨V, hV, haV, hVU⟩
  · refine ⟨{a}, ⟨isOpen_singleton_of_mem h, countable_singleton _⟩, rfl, by simpa using ha⟩
  · refine ⟨{a} ∪ r ⁻¹' (V ∩ D), ⟨isOpen_basic a hV haV, ?_⟩, .inl rfl, ?_⟩
    · refine (countable_singleton a).union ?_
      exact countable_preimage_r.mono fun y hy ↦ hy.2
    · rintro y (rfl | hy)
      · exact ha
      · exact hVU hy


/-- S000064 has P000110. -/
@[pibase_trait]
theorem developableSpace : DevelopableSpace RationalExtensionPlane := by
  refine developableSpace_of_forall_exists Un (fun n x ↦ ?_) (fun n x ↦ ?_) fun x t ht ↦ ?_
  · by_cases h : r x ∈ D
    · rw [Un_of_mem h]; exact isOpen_singleton_of_mem h
    · rw [Un_of_not_mem h]
      exact isOpen_basic x (Metric.isOpen_ball.sdiff (finite_E n).isClosed)
        ⟨Metric.mem_ball_self (by positivity), fun h' ↦ h h'.1⟩
  · exact .inl rfl
  · by_cases hx : r x ∈ D
    · obtain ⟨n, hn⟩ := exists_mem_E hx
      refine ⟨n, fun y hy ↦ ?_⟩
      have hxt : x ∈ t := mem_of_mem_nhds ht
      by_cases hyD : r y ∈ D
      · rw [Un_of_mem hyD] at hy ⊢
        rw [mem_singleton_iff] at hy
        simpa [hy] using hxt
      · rcases hy with hy | ⟨-, hy⟩
        · exact absurd (hy ▸ hx) hyD
        · exact absurd hn hy.1.2
    · obtain ⟨O, hOt, hO, hxO⟩ := mem_nhds_iff.1 ht
      rcases isOpen_iff.1 hO x hxO with h | ⟨V, hV, hxV, hVO⟩
      · exact absurd h hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV _ hxV
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      refine ⟨n, fun y hy ↦ ?_⟩
      have hyx : y = x := by
        rcases hy with hy | ⟨-, hy⟩
        · exact hy.symm
        · exact absurd hy.2 hx
      subst hyx
      rintro z (rfl | ⟨-, hz⟩)
      · exact hOt hxO
      · refine hOt (hVO ⟨hball ?_, hz.2⟩)
        exact lt_trans (Metric.mem_ball.1 hz.1.1) hn

/-- S000064 has P000118. -/
@[pibase_trait]
theorem hasSigmaLocallyFiniteKNetwork : HasSigmaLocallyFiniteKNetwork RationalExtensionPlane := by
  obtain ⟨f, hf⟩ := countable_kC.exists_eq_range kC_nonempty
  refine ⟨⟨kV0 ∪ kC, ?_, fun n ↦ Nat.casesOn n kV0 (fun m ↦ {f m}), ?_, ?_⟩⟩
  · intro K U hK hU hKU
    choose! 𝒜 h1 h2 h3 h4 h5 using fun x (hx : x ∈ K) ↦ exists_kNet_local hU (hKU hx)
    obtain ⟨b, hbK, hbfin, hb⟩ := hK.elim_finite_subcover_image (b := K)
      (c := fun x ↦ ⋃₀ 𝒜 x) (fun x hx ↦ h4 x hx) (fun x hx ↦ mem_iUnion₂.2 ⟨x, hx, h3 x hx⟩)
    refine ⟨⋃ x ∈ b, 𝒜 x, iUnion₂_subset fun x hx ↦ h1 x (hbK hx),
      hbfin.biUnion fun x hx ↦ h2 x (hbK hx), fun y hy ↦ ?_, ?_⟩
    · obtain ⟨x, hxb, hyx⟩ := mem_iUnion₂.1 (hb hy)
      obtain ⟨A, hA, hyA⟩ := hyx
      exact ⟨A, mem_iUnion₂.2 ⟨x, hxb, hA⟩, hyA⟩
    · rintro y ⟨A, hA, hyA⟩
      obtain ⟨x, hxb, hAx⟩ := mem_iUnion₂.1 hA
      exact h5 x (hbK hxb) ⟨A, hAx, hyA⟩
  · ext s
    rw [mem_iUnion]
    constructor
    · rintro (hs | hs)
      · exact ⟨0, hs⟩
      · rw [hf] at hs
        obtain ⟨m, rfl⟩ := hs
        exact ⟨m + 1, rfl⟩
    · rintro ⟨n, hn⟩
      cases n with
      | zero => exact .inl hn
      | succ m => 
        right
        rw [hf]
        exact ⟨m, hn.symm⟩
  · intro n
    cases n with
    | zero => exact locallyFinite_kV0
    | succ m => exact locallyFinite_of_finite _


/-- S000064 has P000166. -/
@[pibase_trait]
theorem hasCoarserSeparableMetrizableTopology :
    HasCoarserSeparableMetrizableTopology RationalExtensionPlane := by
  have hemb : @Topology.IsEmbedding RationalExtensionPlane (ℝ × ℝ)
      (TopologicalSpace.induced r (inferInstance : TopologicalSpace (ℝ × ℝ))) _ r :=
    @Topology.IsEmbedding.mk _ _ (TopologicalSpace.induced r _) _ _
      (@Topology.IsInducing.mk _ _ (TopologicalSpace.induced r _) _ _ rfl) r_injective
  constructor
  refine ⟨TopologicalSpace.induced r (inferInstance : TopologicalSpace (ℝ × ℝ)), ?_, ?_, ?_⟩
  · exact continuous_iff_le_induced.1 continuous_r
  · exact @SecondCountableTopology.to_separableSpace _ (TopologicalSpace.induced r _)
      (@Topology.IsEmbedding.secondCountableTopology _ _ (TopologicalSpace.induced r _) _ _ _ hemb)
  · exact @Topology.IsEmbedding.metrizableSpace _ _ (TopologicalSpace.induced r _) _ _ _ hemb

/-- S000064 has P000227. -/
@[pibase_trait]
theorem hasClosedDiscreteSubsetOfSizeContinuum :
    HasClosedDiscreteSubsetOfSizeContinuum RationalExtensionPlane := by
  have hirr : ¬ IsRatReal (√2) := by
    rintro ⟨q, hq⟩
    exact irrational_sqrt_two ⟨q, hq⟩
  have hnD : ∀ t : ℝ, mk (t, √2) ∈ (r ⁻¹' D)ᶜ := fun t h ↦ hirr h.2
  refine ⟨(r ⁻¹' D)ᶜ, isOpen_preimage_D.isClosed_compl, ?_, ?_⟩
  · rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨a, ha⟩
    rw [isOpen_induced_iff]
    refine ⟨{a} ∪ r ⁻¹' D, ?_, ?_⟩
    · simpa using isOpen_basic a isOpen_univ (mem_univ _)
    · ext ⟨b, hb⟩
      simp only [mem_preimage, mem_union, mem_singleton_iff, mem_compl_iff] at hb ⊢
      simp only [Subtype.mk.injEq]
      tauto
  · refine le_antisymm ?_ ?_
    · calc Cardinal.mk ((r ⁻¹' D)ᶜ : Set RationalExtensionPlane)
          ≤ Cardinal.mk RationalExtensionPlane := Cardinal.mk_set_le _
        _ = Cardinal.mk (ℝ × ℝ) := (Equiv.ofBijective r ⟨r_injective, r_surjective⟩).cardinal_eq
        _ = Cardinal.continuum := by simp [Cardinal.mk_real]
    · have : Function.Injective (fun t : ℝ ↦ (⟨mk (t, √2), hnD t⟩ : ((r ⁻¹' D)ᶜ : Set _))) := by
        intro a b h
        have := congrArg (fun z : ((r ⁻¹' D)ᶜ : Set _) ↦ (r z.1).1) h
        simpa using this
      have := Cardinal.mk_le_of_injective this
      rwa [Cardinal.mk_real] at this


end PiBase.RationalExtensionPlane
