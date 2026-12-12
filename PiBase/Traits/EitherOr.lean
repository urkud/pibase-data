module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.AlmostDiscreteSpace
public import PiBase.Properties.CardinalityEqContinuum
public import PiBase.Properties.LocallyInjectivelyPathConnectedSpace
public import PiBase.Properties.CountableChainCondition
public import PiBase.Spaces.EitherOr

/-!
# Traits of `EitherOr` (S000014)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.EitherOr

/-- The real number underlying a point of `EitherOr`. -/
def v (p : EitherOr) : ℝ := p.ofTopology.val

theorem ext_iff {p q : EitherOr} : p = q ↔ v p = v q :=
  (WithTopology.ofTopology_injective _).eq_iff.symm.trans Subtype.ext_iff

/-- The point of `EitherOr` with value `r`. -/
def pt (r : ℝ) (h : -1 ≤ r ∧ r ≤ 1) : EitherOr := WithTopology.toTopology _ ⟨r, h⟩

@[simp] theorem v_pt (r : ℝ) (h : -1 ≤ r ∧ r ≤ 1) : v (pt r h) = r := rfl

theorem mem_Icc (p : EitherOr) : -1 ≤ v p ∧ v p ≤ 1 := p.ofTopology.2

/-- The point `0`. -/
abbrev z : EitherOr := pt 0 (by norm_num)

/-- The point `1/2`. -/
noncomputable abbrev half : EitherOr := pt (1 / 2) (by norm_num)

/-- The open interval `(-1, 1)`. -/
def I : Set EitherOr := {p | -1 < v p ∧ v p < 1}

theorem z_mem_I : z ∈ I := by simp [I]

theorem half_mem_I : half ∈ I := by norm_num [I]

/-- Open sets of `EitherOr`: `U` is open iff `0 ∉ U` or `(-1, 1) ⊆ U`. -/
theorem isOpen_iff {s : Set EitherOr} : IsOpen s ↔ (z ∈ s → I ⊆ s) := by
  constructor
  · intro hs
    rw [WithTopology.isOpen_iff] at hs
    suffices ∀ s' : Set Carrier, GenerateOpen _ s' →
        (⟨0, by norm_num⟩ ∈ s' → ∀ q : Carrier, -1 < q.val → q.val < 1 → q ∈ s') by
      intro hz p hp
      exact this _ hs hz p.ofTopology hp.1 hp.2
    intro s' hs'
    induction hs' with
    | basic s hs =>
      rcases hs with ⟨x, hx0, rfl⟩ | rfl
      · intro h0; exact absurd h0 (Ne.symm hx0)
      · intro _ q h1 h2; exact ⟨h1, h2⟩
    | univ => intros; trivial
    | inter s t _ _ hs ht =>
      intro h0 q h1 h2; exact ⟨hs h0.1 q h1 h2, ht h0.2 q h1 h2⟩
    | sUnion S _ ih =>
      rintro ⟨s, hsS, h0⟩ q h1 h2
      exact ⟨s, hsS, ih s hsS h0 q h1 h2⟩
  · intro hs
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    by_cases hx0 : v x = 0
    · have hxz : x = z := ext_iff.2 hx0
      refine ⟨I, hs (hxz ▸ hx), ?_, hxz ▸ z_mem_I⟩
      rw [WithTopology.isOpen_iff]
      exact GenerateOpen.basic _ (.inr rfl)
    · refine ⟨{x}, singleton_subset_iff.2 hx, ?_, rfl⟩
      rw [WithTopology.isOpen_iff]
      refine GenerateOpen.basic _ (.inl ⟨v x, hx0, ?_⟩)
      ext q
      exact ext_iff (p := WithTopology.toTopology _ q) (q := x)

theorem isOpen_singleton {x : EitherOr} (hx : x ≠ z) : IsOpen {x} :=
  isOpen_iff.2 fun h ↦ absurd h.symm hx

theorem isOpen_I : IsOpen I := isOpen_iff.2 fun _ ↦ subset_rfl

/-- S000014 has P000016. -/
@[pibase_trait]
theorem compactSpace : CompactSpace EitherOr := by
  refine ⟨isCompact_of_finite_subcover fun U hUo hU ↦ ?_⟩
  have hmem (x : EitherOr) : ∃ i, x ∈ U i := mem_iUnion.1 (hU (mem_univ x))
  obtain ⟨i0, h0⟩ := hmem z
  obtain ⟨i1, h1⟩ := hmem (pt (-1) (by norm_num))
  obtain ⟨i2, h2⟩ := hmem (pt 1 (by norm_num))
  classical
  refine ⟨{i0, i1, i2}, fun x _ ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, mem_iUnion, exists_prop]
  have hx := mem_Icc x
  by_cases ha : v x = -1
  · exact ⟨i1, by simp, (ext_iff.2 (by simpa using ha) : x = pt (-1) (by norm_num)) ▸ h1⟩
  by_cases hb : v x = 1
  · exact ⟨i2, by simp, (ext_iff.2 (by simpa using hb) : x = pt 1 (by norm_num)) ▸ h2⟩
  exact ⟨i0, by simp, isOpen_iff.1 (hUo i0) h0
    ⟨lt_of_le_of_ne hx.1 (Ne.symm ha), lt_of_le_of_ne hx.2 hb⟩⟩

/-- S000014 has P000065. -/
@[pibase_trait]
theorem cardinalityEqContinuum : CardinalityEqContinuum EitherOr :=
  ⟨by
    rw [Cardinal.mk_congr (WithTopology.equiv Carrier _)]
    exact Cardinal.mk_Icc_real (by norm_num : (-1 : ℝ) < 1)⟩

/-- S000014 has P000029 false. -/
@[pibase_trait]
theorem not_countableChainCondition : ¬CountableChainCondition EitherOr := by
  rintro ⟨hc⟩
  have hc := hc ((fun x ↦ {x}) '' {z}ᶜ) (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨isOpen_singleton hx, singleton_nonempty _⟩) (by
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne
    exact disjoint_singleton.2 fun h ↦ hne (congrArg (fun z ↦ ({z} : Set _)) h))
  have hcount : (univ : Set EitherOr).Countable :=
    ((countable_of_injective_of_countable_image singleton_injective.injOn hc).union
      (countable_singleton z)).mono (by simp)
  have := Cardinal.mk_le_aleph0_iff.2 (countable_univ_iff.1 hcount)
  rw [cardinalityEqContinuum.eq] at this
  exact Cardinal.aleph0_lt_continuum.not_ge this

/-- S000014 has P000036 false. -/
@[pibase_trait]
theorem not_preconnectedSpace : ¬PreconnectedSpace EitherOr := by
  intro hc
  set m : EitherOr := pt (-1) (by norm_num)
  have hmz : m ≠ z := by rw [Ne, ext_iff]; norm_num [m]
  have hcl : IsClopen {m} := by
    refine ⟨⟨isOpen_iff.2 fun hz x hx ↦ ?_⟩, isOpen_singleton hmz⟩
    rintro rfl
    exact absurd hx.1 (by simp [m])
  rcases isClopen_iff.1 hcl with h | h
  · exact (singleton_nonempty _).ne_empty h
  · exact hmz ((h ▸ mem_univ z : z ∈ ({m} : Set EitherOr))).symm

/-- S000014 has P000043 false. -/
@[pibase_trait]
theorem not_locallyInjectivelyPathConnectedSpace :
    ¬LocallyInjectivelyPathConnectedSpace EitherOr := by
  rintro ⟨hB⟩
  obtain ⟨U, ⟨hUo, hU⟩, hzU, -⟩ := hB.exists_subset_of_mem_open (mem_univ z) isOpen_univ
  have hhU : half ∈ U := isOpen_iff.1 hUo hzU half_mem_I
  have hne : (⟨z, hzU⟩ : U) ≠ ⟨half, hhU⟩ := by
    rw [Ne, Subtype.mk.injEq, ext_iff]; norm_num
  obtain ⟨γ, hγ⟩ := hU.exists_path _ _ hne
  have hhz : half ≠ z := by rw [Ne, ext_iff]; norm_num
  have hopen : IsOpen ((fun t ↦ (γ t : EitherOr)) ⁻¹' {half}) :=
    (isOpen_singleton hhz).preimage (continuous_subtypeVal.comp γ.continuous)
  have heq : (fun t ↦ (γ t : EitherOr)) ⁻¹' {half} = {1} := by
    ext t
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro ht
      exact hγ (Subtype.ext (ht.trans (congrArg Subtype.val γ.target).symm))
    · rintro rfl
      exact congrArg Subtype.val γ.target
  rw [heq] at hopen
  rcases isClopen_iff.1 ⟨isClosed_singleton, hopen⟩ with h' | h'
  · exact (singleton_nonempty _).ne_empty h'
  · have : (0 : unitInterval) ∈ ({1} : Set unitInterval) := h' ▸ mem_univ _
    exact zero_ne_one (mem_singleton_iff.1 this)

/-- S000014 has P000049 false. -/
@[pibase_trait]
theorem not_extremallyDisconnected : ¬ExtremallyDisconnected EitherOr := by
  intro hE
  have hhz : half ≠ z := by rw [Ne, ext_iff]; norm_num
  have ho := hE.open_closure _ (isOpen_singleton hhz)
  by_cases hz : z ∈ closure {half}
  · have hsub : closure {half} ⊆ {z, half} := by
      refine closure_minimal (by simp) ⟨isOpen_iff.2 fun hz' ↦ ?_⟩
      exact absurd (mem_insert _ _) hz'
    have hq : pt (-1 / 2) (by norm_num) ∈ I := by norm_num [I]
    have := hsub (isOpen_iff.1 ho hz hq)
    simp only [mem_insert_iff, mem_singleton_iff, ext_iff, v_pt] at this
    norm_num at this
  · have hcl : IsOpen (closure {half})ᶜ := isClosed_closure.isOpen_compl
    exact isOpen_iff.1 hcl hz half_mem_I (subset_closure rfl)

/-- S000014 has P000090. -/
@[pibase_trait]
theorem alexandrovDiscrete : AlexandrovDiscrete EitherOr where
  isOpen_sInter _ hS := isOpen_iff.2 fun hz ↦
    subset_sInter fun s hs ↦ isOpen_iff.1 (hS s hs) (hz s hs)

/-- S000014 has P000203. -/
@[pibase_trait]
theorem almostDiscreteSpace : AlmostDiscreteSpace EitherOr := by
  refine ⟨z, fun hz ↦ ?_, fun x hx ↦ isOpen_singleton hx⟩
  have := isOpen_iff.1 hz rfl half_mem_I
  rw [mem_singleton_iff, ext_iff] at this
  norm_num at this

end PiBase.EitherOr
