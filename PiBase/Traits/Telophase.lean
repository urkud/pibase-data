module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.LocallyEuclideanHalfLine
public import PiBase.Properties.HereditarilyParacompactSpace
public import PiBase.Properties.HasCutPoint
public import PiBase.Properties.SemiHausdorffSpace
public import PiBase.Properties.LocallyEuclideanSpace
public import PiBase.Properties.DevelopableSpace
public import PiBase.Properties.HasClosedRetracts
public import PiBase.Properties.FixedPointProperty
public import PiBase.Properties.RothbergerSpace
public import PiBase.Properties.CozeroComplementedSpace
public import PiBase.Properties.StronglyConnectedSpace
public import PiBase.Properties.InjectivelyPathConnectedSpace
public import PiBase.Spaces.Telophase
public import PiBase.Lemmas.RothbergerInterval

/-!
# Traits of `Telophase` (S000065)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace
open scoped unitInterval

namespace PiBase.Telophase


/-- The copy of `[0, 1]` in `Telophase`. -/
def lft (t : I) : Telophase := WithTopology.toTopology _ (Sum.inl t)

/-- The extra point `1*`. -/
def rgt : Telophase := WithTopology.toTopology _ (Sum.inr ())

private def fam : Set (Set (I ⊕ Unit)) :=
    ({S | ∃ V : Set I, IsOpen V ∧ S = {x : (I ⊕ Unit) | ∃ t ∈ V, x = Sum.inl t}} ∪
      {S | ∃ a : ℝ, a < 1 ∧ S = {x : (I ⊕ Unit) | x = Sum.inr () ∨
        ∃ t : I, x = Sum.inl t ∧ a < t.val ∧ t.val < 1}})

private def P (S : Set (I ⊕ Unit)) : Prop := IsOpen (Sum.inl ⁻¹' S) ∧
    (Sum.inr () ∈ S → ∃ a : ℝ, a < 1 ∧ ∀ t : I, a < t.val → t.val < 1 → Sum.inl t ∈ S)

private theorem gen_iff (S : Set (I ⊕ Unit)) : IsOpen[generateFrom fam] S ↔ P S := by
  constructor
  · intro h
    induction h with
    | basic s hs =>
      rcases hs with ⟨V, hV, rfl⟩ | ⟨a, ha, rfl⟩
      · refine ⟨?_, by simp⟩
        convert hV using 1
        ext t
        constructor
        · rintro ⟨u, hu, h⟩
          cases h
          exact hu
        · intro ht
          exact ⟨t, ht, rfl⟩
      · refine ⟨?_, fun _ ↦ ⟨a, ha, fun t h1 h2 ↦ Or.inr ⟨t, rfl, h1, h2⟩⟩⟩
        convert (isOpen_Ioo (a := a) (b := 1)).preimage continuous_subtypeVal using 1
        ext t
        constructor
        · rintro (h | ⟨u, h, h1, h2⟩)
          · cases h
          · cases h
            exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact Or.inr ⟨t, rfl, h1, h2⟩
    | univ => exact ⟨by simp, fun _ ↦ ⟨0, zero_lt_one, by simp⟩⟩
    | inter s t _ _ ihs iht =>
      refine ⟨ihs.1.inter iht.1, fun h ↦ ?_⟩
      obtain ⟨a, ha, h1⟩ := ihs.2 h.1
      obtain ⟨b, hb, h2⟩ := iht.2 h.2
      refine ⟨max a b, max_lt ha hb, fun u hu1 hu2 ↦
        ⟨h1 u (lt_of_le_of_lt (le_max_left _ _) hu1) hu2,
        h2 u (lt_of_le_of_lt (le_max_right _ _) hu1) hu2⟩⟩
    | sUnion s _ ih =>
      refine ⟨?_, fun h ↦ ?_⟩
      · have : Sum.inl ⁻¹' (⋃₀ s) = ⋃ u ∈ s, Sum.inl ⁻¹' u := by ext; simp
        rw [this]
        exact isOpen_biUnion fun u hu ↦ (ih u hu).1
      · obtain ⟨u, hu, hru⟩ := h
        obtain ⟨a, ha, h1⟩ := (ih u hu).2 hru
        exact ⟨a, ha, fun t h2 h3 ↦ ⟨u, hu, h1 t h2 h3⟩⟩
  · rintro ⟨h1, h2⟩
    by_cases hr : Sum.inr () ∈ S
    · obtain ⟨a, ha, h3⟩ := h2 hr
      have : S = {x : (I ⊕ Unit) | ∃ t ∈ (Sum.inl ⁻¹' S : Set I), x = Sum.inl t} ∪
          {x : (I ⊕ Unit) | x = Sum.inr () ∨
            ∃ t : I, x = Sum.inl t ∧ a < t.val ∧ t.val < 1} := by
        ext x
        rcases x with t | ⟨⟩
        · constructor
          · intro h; exact Or.inl ⟨t, h, rfl⟩
          · rintro (⟨s, hs, h⟩ | h | ⟨s, h, h2, h3'⟩)
            · cases h; exact hs
            · cases h
            · cases h; exact h3 _ h2 h3'
        · exact iff_of_true hr (Or.inr (Or.inl rfl))
      rw [this]
      have m1 : {x : (I ⊕ Unit) | ∃ t ∈ (Sum.inl ⁻¹' S : Set I), x = Sum.inl t} ∈ fam :=
        Or.inl ⟨_, h1, rfl⟩
      have m2 : {x : (I ⊕ Unit) | x = Sum.inr () ∨
            ∃ t : I, x = Sum.inl t ∧ a < t.val ∧ t.val < 1} ∈ fam := Or.inr ⟨a, ha, rfl⟩
      have o1 : IsOpen[generateFrom fam] {x : (I ⊕ Unit) |
          ∃ t ∈ (Sum.inl ⁻¹' S : Set I), x = Sum.inl t} := GenerateOpen.basic _ m1
      have o2 : IsOpen[generateFrom fam] {x : (I ⊕ Unit) | x = Sum.inr () ∨
            ∃ t : I, x = Sum.inl t ∧ a < t.val ∧ t.val < 1} := GenerateOpen.basic _ m2
      exact @IsOpen.union _ _ _ (generateFrom fam) o1 o2
    · have : S = {x : (I ⊕ Unit) | ∃ t ∈ (Sum.inl ⁻¹' S : Set I), x = Sum.inl t} := by
        ext x
        rcases x with t | ⟨⟩
        · constructor
          · intro h; exact ⟨t, h, rfl⟩
          · rintro ⟨u, hu, h⟩
            cases h; exact hu
        · exact iff_of_false hr (by rintro ⟨u, _, h⟩; cases h)
      rw [this]
      have m1 : {x : (I ⊕ Unit) | ∃ t ∈ (Sum.inl ⁻¹' S : Set I), x = Sum.inl t} ∈ fam :=
        Or.inl ⟨_, h1, rfl⟩
      exact GenerateOpen.basic _ m1

theorem isOpen_iff (S : Set Telophase) : IsOpen S ↔ IsOpen (lft ⁻¹' S) ∧
    (rgt ∈ S → ∃ a : ℝ, a < 1 ∧ ∀ t : I, a < t.val → t.val < 1 → lft t ∈ S) :=
  gen_iff (WithTopology.toTopology _ ⁻¹' S)


theorem lft_injective : Function.Injective lft := fun a b h ↦ by
  have := WithTopology.toTopology_injective _ h
  exact Sum.inl_injective this

theorem lft_ne_rgt (t : I) : lft t ≠ rgt := fun h ↦
  Sum.inl_ne_inr (WithTopology.toTopology_injective _ h)

theorem cases_pt (x : Telophase) : (∃ t, x = lft t) ∨ x = rgt := by
  obtain ⟨y, rfl⟩ := WithTopology.toTopology_surjective _ x
  rcases y with t | ⟨⟩
  · exact Or.inl ⟨t, rfl⟩
  · exact Or.inr rfl

theorem continuous_lft : Continuous lft :=
  continuous_def.2 fun _ hS ↦ ((isOpen_iff _).1 hS).1

open Classical in
/-- The map from the second copy of `[0, 1]`, sending `1` to `1*`. -/
noncomputable def grt (t : I) : Telophase := if t = 1 then rgt else lft t

theorem grt_one : grt 1 = rgt := by simp [grt]

theorem grt_of_ne {t : I} (h : t ≠ 1) : grt t = lft t := by simp [grt, h]

theorem continuous_grt : Continuous grt := by
  refine continuous_def.2 fun S hS ↦ ?_
  obtain ⟨h1, h2⟩ := (isOpen_iff _).1 hS
  by_cases hr : rgt ∈ S
  · obtain ⟨a, ha, h3⟩ := h2 hr
    have : grt ⁻¹' S = (lft ⁻¹' S \ {1}) ∪ {t : I | a < t.val} := by
      ext t
      by_cases ht : t = 1
      · subst ht; simp [grt_one, hr, ha]
      · have : t.val < 1 := lt_of_le_of_ne t.2.2 fun h ↦ ht (Subtype.ext h)
        simp [grt_of_ne ht, ht]
        intro h; exact h3 t h ‹_›
    rw [this]
    exact (h1.sdiff isClosed_singleton).union (isOpen_lt continuous_const continuous_subtypeVal)
  · have : grt ⁻¹' S = lft ⁻¹' S \ {1} := by
      ext t
      by_cases ht : t = 1
      · subst ht; simp [grt_one, hr]
      · simp [grt_of_ne ht, ht]
    rw [this]
    exact h1.sdiff isClosed_singleton

/-- The canonical surjection `[0, 1] ⊕ [0, 1] → Telophase`. -/
noncomputable def jmap : I ⊕ I → Telophase := Sum.elim lft grt

theorem continuous_jmap : Continuous jmap := continuous_lft.sumElim continuous_grt

theorem surjective_jmap : Function.Surjective jmap := fun x ↦ by
  rcases cases_pt x with ⟨t, rfl⟩ | rfl
  · exact ⟨Sum.inl t, rfl⟩
  · exact ⟨Sum.inr 1, grt_one⟩

theorem isQuotientMap_jmap : Topology.IsQuotientMap jmap := by
  rw [Topology.isQuotientMap_iff, Topology.isCoinducing_iff]
  refine ⟨fun S ↦ ⟨fun h ↦ ?_, fun h ↦ h.preimage continuous_jmap⟩, surjective_jmap⟩
  rw [isOpen_iff]
  have h1 : IsOpen (lft ⁻¹' S) := h.preimage (continuous_inl (X := I) (Y := I))
  have h2 : IsOpen (grt ⁻¹' S) := h.preimage (continuous_inr (X := I) (Y := I))
  refine ⟨h1, fun hr ↦ ?_⟩
  have h3 : (1 : I) ∈ grt ⁻¹' S := by simpa [grt_one] using hr
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h2 1 h3
  refine ⟨1 - ε, by linarith, fun t ht1 ht2 ↦ ?_⟩
  have ht : t ≠ 1 := fun h ↦ by simp [h] at ht2
  have := hball (a := t) (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    rw [abs_sub_comm, abs_of_nonneg (by simp; exact t.2.2)]
    simp; linarith)
  simpa [grt_of_ne ht] using this


/-- A map out of `Telophase`, given by a function on `[0, 1]` and the image of `1*`. -/
def elimT {Y : Type*} (f : I → Y) (c : Y) (x : Telophase) : Y :=
  Sum.elim f (fun _ ↦ c) (WithTopology.ofTopology x)

@[simp] theorem elimT_lft {Y : Type*} (f : I → Y) (c : Y) (t : I) : elimT f c (lft t) = f t := rfl

@[simp] theorem elimT_rgt {Y : Type*} (f : I → Y) (c : Y) : elimT f c rgt = c := rfl

theorem continuous_elimT {Y : Type*} [TopologicalSpace Y] {f : I → Y} (hf : Continuous f) {c : Y}
    (hc : f 1 = c) : Continuous (elimT f c) := by
  rw [isQuotientMap_jmap.continuous_iff]
  have : elimT f c ∘ jmap = Sum.elim f f := by
    ext (t | t)
    · rfl
    · by_cases ht : t = 1
      · subst ht; simp [jmap, grt_one, hc]
      · simp [jmap, grt_of_ne ht]
  rw [this]
  exact hf.sumElim hf

/-- The projection `Telophase → [0, 1]` identifying `1*` with `1`. -/
def pr : Telophase → I := elimT id 1

theorem continuous_pr : Continuous pr := continuous_elimT continuous_id rfl

@[simp] theorem pr_lft (t : I) : pr (lft t) = t := rfl

@[simp] theorem pr_rgt : pr rgt = 1 := rfl

theorem exists_lt_one_mem_of_isOpen {V : Set I} (hV : IsOpen V) (h : (1 : I) ∈ V) {a : ℝ}
    (ha : a < 1) : ∃ t ∈ V, a < t.val ∧ t.val < 1 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV 1 h
  set b : ℝ := max (max a (1 - ε)) 0 with hb
  have hb1 : b < 1 := max_lt (max_lt ha (by linarith)) one_pos
  have hb2 : a ≤ b := (le_max_left _ _).trans (le_max_left _ _)
  have hb3 : 1 - ε ≤ b := (le_max_right _ _).trans (le_max_left _ _)
  have hb4 : 0 ≤ b := le_max_right _ _
  set m : ℝ := (b + 1) / 2 with hm
  have h2 : b < m := by rw [hm]; linarith
  have h3 : m < 1 := by rw [hm]; linarith
  refine ⟨⟨m, by linarith, h3.le⟩, hball ?_, by linarith, h3⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
  rw [abs_sub_comm, abs_of_nonneg (by simp; exact h3.le)]
  simp; linarith


/-- S000065 has P000016. -/
@[pibase_trait]
theorem compactSpace : CompactSpace Telophase :=
  ⟨by rw [← surjective_jmap.range_eq]; exact isCompact_range continuous_jmap⟩

/-- S000065 has P000060 false. -/
@[pibase_trait]
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace Telophase := by
  rintro ⟨h⟩
  have := h ⟨fun x ↦ (pr x : ℝ), continuous_subtypeVal.comp continuous_pr⟩ (lft 0) (lft 1)
  simp at this

theorem range_lft : range lft = {rgt}ᶜ := by
  ext x
  rcases cases_pt x with ⟨t, rfl⟩ | rfl
  · simp [lft_ne_rgt]
  · constructor
    · rintro ⟨t, ht⟩
      exact absurd ht (lft_ne_rgt t)
    · intro h
      exact absurd rfl h

theorem not_isOpen_singleton_rgt : ¬IsOpen ({rgt} : Set Telophase) := by
  intro h
  obtain ⟨-, h2⟩ := (isOpen_iff _).1 h
  obtain ⟨a, ha, h3⟩ := h2 rfl
  obtain ⟨t, -, h4, h5⟩ := exists_lt_one_mem_of_isOpen isOpen_univ (mem_univ _) ha
  exact lft_ne_rgt t (h3 t h4 h5)

/-- S000065 has P000101 false. -/
@[pibase_trait]
theorem not_hasClosedRetracts : ¬HasClosedRetracts Telophase := by
  rintro ⟨h⟩
  have hF : Continuous (elimT lft (lft 1)) := continuous_elimT continuous_lft rfl
  have hmem : ∀ x, elimT lft (lft 1) x ∈ range lft := fun x ↦ by
    rcases cases_pt x with ⟨t, rfl⟩ | rfl
    · exact ⟨t, rfl⟩
    · exact ⟨1, rfl⟩
  have := h (range lft) ⟨fun x ↦ ⟨_, hmem x⟩, hF.subtype_mk _, by
    rintro ⟨_, t, rfl⟩
    rfl⟩
  rw [range_lft, isClosed_compl_iff] at this
  exact not_isOpen_singleton_rgt this

/-- The map `t ↦ (1 + t) / 2` on `[0, 1]`. -/
noncomputable def avg (t : I) : I := ⟨(1 + t.val) / 2, by have := t.2.1; positivity, by
  have := t.2.2; linarith⟩

theorem continuous_avg : Continuous avg :=
  Continuous.subtype_mk (by fun_prop) _

/-- S000065 has P000089 false. -/
@[pibase_trait]
theorem not_fixedPointProperty : ¬FixedPointProperty Telophase := by
  rintro ⟨h⟩
  let F : Telophase → Telophase := elimT (fun t ↦ grt (avg t)) (lft 1)
  have hF : Continuous F := by
    rw [isQuotientMap_jmap.continuous_iff]
    let ψ : I ⊕ I → I ⊕ I := Sum.elim (fun t ↦ Sum.inr (avg t)) (fun t ↦ Sum.inl (avg t))
    have hψ : Continuous ψ :=
      (continuous_inr.comp continuous_avg).sumElim (continuous_inl.comp continuous_avg)
    have : F ∘ jmap = jmap ∘ ψ := by
      ext (t | t)
      · rfl
      · by_cases ht : t = 1
        · subst ht
          have : avg 1 = 1 := Subtype.ext (by simp [avg])
          simp [F, jmap, ψ, grt_one, this]
        · have h1 : avg t ≠ 1 := fun h' ↦ ht (by
            have := congrArg Subtype.val h'
            simp [avg] at this
            have h2 : t.val = 1 := by linarith
            exact Subtype.ext h2)
          simp [F, jmap, ψ, grt_of_ne ht, grt_of_ne h1]
    rw [this]
    exact continuous_jmap.comp hψ
  obtain ⟨x, hx⟩ := h ⟨F, hF⟩
  rcases cases_pt x with ⟨t, rfl⟩ | rfl
  · have hx' : grt (avg t) = lft t := hx
    by_cases h1 : avg t = 1
    · rw [h1, grt_one] at hx'
      exact lft_ne_rgt t hx'.symm
    · rw [grt_of_ne h1] at hx'
      have := congrArg Subtype.val (lft_injective hx')
      apply h1
      apply Subtype.ext
      simp only [avg] at this ⊢
      simp only [Set.Icc.coe_one]
      linarith
  · exact lft_ne_rgt 1 hx


/-- S000065 has P000169 false. -/
@[pibase_trait]
theorem not_semiHausdorffSpace : ¬SemiHausdorffSpace Telophase := by
  rintro ⟨h⟩
  obtain ⟨U, hU, hreg, hx, hy⟩ := h rgt (lft 1) (lft_ne_rgt 1).symm
  obtain ⟨a, ha, h3⟩ := ((isOpen_iff _).1 hU).2 hx
  have hW : IsOpen (lft '' {t : I | a < t.val}) := by
    rw [isOpen_iff]
    refine ⟨?_, ?_⟩
    · rw [lft_injective.preimage_image]
      exact isOpen_lt continuous_const continuous_subtypeVal
    · rintro ⟨t, -, ht⟩
      exact absurd ht (lft_ne_rgt t)
  have hsub : lft '' {t : I | a < t.val} ⊆ closure U := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases ht1 : t.val < 1
    · exact subset_closure (h3 t ht ht1)
    · have : t = 1 := Subtype.ext (le_antisymm t.2.2 (not_lt.1 ht1))
      subst this
      rw [mem_closure_iff]
      intro o ho h1o
      obtain ⟨t', ht', h4, h5⟩ := exists_lt_one_mem_of_isOpen (ho.preimage continuous_lft) h1o ha
      exact ⟨lft t', ht', h3 t' h4 h5⟩
  have : lft 1 ∈ interior (closure U) :=
    interior_maximal hsub hW ⟨1, by simpa using ha, rfl⟩
  rw [hreg] at this
  exact hy this

/-- S000065 has P000199. -/
@[pibase_trait]
theorem contractibleSpace : ContractibleSpace Telophase := by
  rw [contractible_iff_id_nullhomotopic]
  let Hf : I → Telophase → Telophase := fun s ↦
    elimT (fun t ↦ lft (unitInterval.symm s * t)) (grt (unitInterval.symm s))
  have hjm : ∀ s t, Hf s (jmap (Sum.inr t)) = jmap (Sum.inr (unitInterval.symm s * t)) := by
    intro s t
    by_cases ht : t = 1
    · subst ht
      simp [Hf, jmap, grt_one]
    · have : unitInterval.symm s * t ≠ 1 := by
        intro h
        apply ht
        have h1 := congrArg Subtype.val h
        have h2 := t.2.2
        have h3 := t.2.1
        have h4 := (unitInterval.symm s).2.1
        have h5 := (unitInterval.symm s).2.2
        simp only [Set.Icc.coe_mul, Set.Icc.coe_one] at h1
        apply Subtype.ext
        simp only [Set.Icc.coe_one]
        nlinarith
      simp [Hf, jmap, grt_of_ne ht, grt_of_ne this]
  have hcont : Continuous fun p : I × Telophase ↦ Hf p.1 p.2 := by
    refine isQuotientMap_jmap.continuous_lift_prod_right ?_
    let φ : I × (I ⊕ I) → Telophase := fun p ↦
      jmap (Sum.elim (fun t ↦ Sum.inl (unitInterval.symm p.1 * t))
        (fun t ↦ Sum.inr (unitInterval.symm p.1 * t)) p.2)
    have hφ : Continuous φ := by
      refine continuous_jmap.comp ?_
      let e := Homeomorph.prodSumDistrib (X := I) (Y := I) (Z := I)
      have : Continuous (Sum.elim (fun q : I × I ↦ (Sum.inl (unitInterval.symm q.1 * q.2) : I ⊕ I))
          (fun q : I × I ↦ (Sum.inr (unitInterval.symm q.1 * q.2) : I ⊕ I))) :=
        (continuous_inl.comp (by fun_prop)).sumElim (continuous_inr.comp (by fun_prop))
      convert this.comp e.continuous using 1
      ext ⟨s, (t | t)⟩ <;> rfl
    have : (fun p : I × (I ⊕ I) ↦ Hf p.1 (jmap p.2)) = φ := by
      funext ⟨s, y⟩
      rcases y with t | t
      · rfl
      · exact hjm s t
    rw [this]
    exact hφ
  refine ⟨lft 0, ⟨⟨⟨fun p ↦ Hf p.1 p.2, hcont⟩, ?_, ?_⟩⟩⟩
  · intro x
    rcases cases_pt x with ⟨t, rfl⟩ | rfl
    · simp [Hf]
    · simp [Hf, grt_one]
  · intro x
    rcases cases_pt x with ⟨t, rfl⟩ | rfl
    · simp [Hf]
    · have : (0 : I) ≠ 1 := by simp
      simp [Hf, grt_of_ne this]


/-- S000065 has P000204. -/
@[pibase_trait]
theorem hasCutPoint : HasCutPoint Telophase := by
  have := contractibleSpace
  let h : I := ⟨1 / 2, by norm_num, by norm_num⟩
  refine { exists_cutPoint := ⟨lft h, fun hc ↦ ?_⟩ }
  have := hc (pr ⁻¹' Iio h) (pr ⁻¹' Ioi h) (isOpen_Iio.preimage continuous_pr)
    (isOpen_Ioi.preimage continuous_pr) ?_ ⟨lft 0, ?_, ?_⟩ ⟨rgt, ?_, ?_⟩
  · obtain ⟨x, -, hx1, hx2⟩ := this
    have h1 : pr x < h := hx1
    have h2 : h < pr x := hx2
    exact lt_asymm h1 h2
  · intro x hx
    rcases cases_pt x with ⟨t, rfl⟩ | rfl
    · rcases lt_trichotomy t h with h1 | h1 | h1
      · exact Or.inl h1
      · exact absurd (by subst h1; rfl : lft t ∈ ({lft h} : Set Telophase)) hx
      · exact Or.inr h1
    · right
      show h < 1
      exact Subtype.mk_lt_mk.2 (by norm_num)
  · intro h0
    have := congrArg Subtype.val (lft_injective h0)
    simp [h] at this
  · show (0 : I) < h
    exact Subtype.mk_lt_mk.2 (by norm_num)
  · exact (lft_ne_rgt h).symm
  · show h < 1
    exact Subtype.mk_lt_mk.2 (by norm_num)


theorem isOpenMap_pr : IsOpenMap pr := by
  intro O hO
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨h1, h2⟩ := (isOpen_iff _).1 hO
  rcases cases_pt x with ⟨t, rfl⟩ | rfl
  · refine Filter.mem_of_superset (h1.mem_nhds hx) fun s hs ↦ ⟨lft s, hs, rfl⟩
  · obtain ⟨a, ha, h3⟩ := h2 hx
    have ho : IsOpen {s : I | a < s.val} := isOpen_lt continuous_const continuous_subtypeVal
    refine Filter.mem_of_superset (ho.mem_nhds (show a < ((1 : I) : ℝ) by simpa using ha))
      fun s hs ↦ ?_
    by_cases hs1 : s = 1
    · exact ⟨rgt, hx, by simp [hs1]⟩
    · refine ⟨lft s, h3 s hs (lt_of_le_of_ne s.2.2 fun h ↦ hs1 (Subtype.ext h)), rfl⟩

/-- A continuous real function on `Telophase` takes the same value at `1*` and `1`. -/
theorem map_rgt_eq (f : Telophase → ℝ) (hf : Continuous f) : f rgt = f (lft 1) := by
  by_contra hne
  have hpos : 0 < dist (f rgt) (f (lft 1)) := dist_pos.2 hne
  set ε := dist (f rgt) (f (lft 1)) / 2 with hε
  have h1 : IsOpen (f ⁻¹' Metric.ball (f rgt) ε) := Metric.isOpen_ball.preimage hf
  have h2 : IsOpen (f ⁻¹' Metric.ball (f (lft 1)) ε) := Metric.isOpen_ball.preimage hf
  obtain ⟨a, ha, h3⟩ := ((isOpen_iff _).1 h1).2 (by simp; linarith)
  obtain ⟨t, ht, h4, h5⟩ := exists_lt_one_mem_of_isOpen (h2.preimage continuous_lft)
    (by simp; linarith) ha
  have h6 := h3 t h4 h5
  simp only [mem_preimage, Metric.mem_ball] at ht h6
  have := dist_triangle_left (f rgt) (f (lft 1)) (f (lft t))
  linarith

/-- S000065 has P000061. -/
@[pibase_trait]
theorem cozeroComplementedSpace : CozeroComplementedSpace Telophase := by
  refine ⟨fun f ↦ ?_⟩
  set ft : I → ℝ := fun t ↦ f (lft t) with hft
  have hftc : Continuous ft := f.continuous.comp continuous_lft
  have hfpr : ∀ x, f x = ft (pr x) := fun x ↦ by
    rcases cases_pt x with ⟨t, rfl⟩ | rfl
    · rfl
    · exact map_rgt_eq f f.continuous
  set U : Set I := {t | ft t ≠ 0} with hU
  have hUo : IsOpen U := isOpen_ne_fun hftc continuous_const
  by_cases hF : (closure U).Nonempty
  · let gt : I → ℝ := fun t ↦ Metric.infDist t (closure U)
    have hgc : Continuous gt := Metric.continuous_infDist_pt _
    refine ⟨⟨fun x ↦ gt (pr x), hgc.comp continuous_pr⟩, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro x hx hx'
      have hx2 : ft (pr x) ≠ 0 := by rw [← hfpr]; exact hx
      have : pr x ∈ closure U := subset_closure hx2
      exact hx' ((isClosed_closure.mem_iff_infDist_zero hF).1 this)
    · have hd : Dense (U ∪ (closure U)ᶜ) := by
        rw [dense_iff_closure_eq, eq_univ_iff_forall]
        intro x
        by_cases hx : x ∈ closure U
        · exact closure_mono subset_union_left hx
        · exact subset_closure (Or.inr hx)
      have := hd.preimage isOpenMap_pr
      refine this.mono fun x hx ↦ ?_
      rcases hx with hx | hx
      · refine Or.inl ?_
        show f x ≠ 0
        rw [hfpr]; exact hx
      · refine Or.inr ?_
        show Metric.infDist (pr x) (closure U) ≠ 0
        intro h
        exact hx ((isClosed_closure.mem_iff_infDist_zero hF).2 h)
  · rw [not_nonempty_iff_eq_empty] at hF
    refine ⟨⟨fun _ ↦ 1, continuous_const⟩, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro x hx
      have hx2 : ft (pr x) ≠ 0 := by rw [← hfpr]; exact hx
      have : pr x ∈ closure U := subset_closure hx2
      rw [hF] at this
      exact absurd this (Set.notMem_empty _)
    · convert dense_univ
      ext x
      simp


/-- S000065 has P000038 false. -/
@[pibase_trait]
theorem not_injectivelyPathConnectedSpace : ¬InjectivelyPathConnectedSpace Telophase := by
  rintro ⟨h⟩
  obtain ⟨γ, hγ⟩ := h (lft 1) rgt (lft_ne_rgt 1)
  let k : I → I := fun s ↦ pr (γ s)
  have hkc : Continuous k := continuous_pr.comp γ.continuous
  have hk0 : k 0 = 1 := by simp [k]
  have hk1 : k 1 = 1 := by simp [k]
  have hγk : ∀ s, s ≠ 1 → γ s = lft (k s) := fun s hs ↦ by
    rcases cases_pt (γ s) with ⟨t, ht⟩ | ht
    · simp [k, ht]
    · exact absurd (hγ (ht.trans γ.target.symm)) hs
  have hinj : ∀ s s', s ≠ 1 → s' ≠ 1 → k s = k s' → s = s' := fun s s' hs hs' h ↦
    hγ (by rw [hγk s hs, hγk s' hs', h])
  let a : I := ⟨1 / 4, by norm_num, by norm_num⟩
  let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let b : I := ⟨3 / 4, by norm_num, by norm_num⟩
  have ha1 : a < m := Subtype.mk_lt_mk.2 (by norm_num)
  have hmb : m < b := Subtype.mk_lt_mk.2 (by norm_num)
  have hb1 : b < 1 := Subtype.mk_lt_mk.2 (by norm_num)
  have h0a : (0 : I) < a := Subtype.mk_lt_mk.2 (by norm_num)
  have hmne : m ≠ 1 := (hmb.trans hb1).ne
  have hm1 : k m ≠ 1 := fun h ↦ by
    have := hinj m 0 hmne (by simp) (h.trans hk0.symm)
    exact (h0a.trans ha1).ne this.symm
  have hle : ∀ x : I, x ≤ 1 := fun x ↦ show x.val ≤ 1 from x.2.2
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (ha1.le.trans hmb.le) hkc.continuousOn
    (fun s hs s' hs' h ↦ hinj s s' (hs.2.trans_lt hb1).ne (hs'.2.trans_lt hb1).ne h)
    with hmono | hanti
  · have hlt : k a < k m := hmono ⟨le_rfl, ha1.le.trans hmb.le⟩ ⟨ha1.le, hmb.le⟩ ha1
    obtain ⟨s, hs, hks⟩ := intermediate_value_Icc' h0a.le hkc.continuousOn
      (show k m ∈ Icc (k a) (k 0) from ⟨hlt.le, by rw [hk0]; exact hle _⟩)
    have hs1 : s ≠ 1 := (hs.2.trans_lt (ha1.trans (hmb.trans hb1))).ne
    have := hinj s m hs1 hmne hks
    exact (hs.2.trans_lt ha1).ne this
  · have hlt : k b < k m := hanti ⟨ha1.le, hmb.le⟩ ⟨ha1.le.trans hmb.le, le_rfl⟩ hmb
    obtain ⟨s, hs, hks⟩ := intermediate_value_Icc hb1.le hkc.continuousOn
      (show k m ∈ Icc (k b) (k 1) from ⟨hlt.le, by rw [hk1]; exact hle _⟩)
    have hs1 : s ≠ 1 := fun h ↦ hm1 (by rw [← hks, h, hk1])
    have := hinj s m hs1 hmne hks
    exact (hmb.trans_le hs.1).ne this.symm


theorem isOpen_lft_image {O : Set I} (hO : IsOpen O) : IsOpen (lft '' O) := by
  rw [isOpen_iff, lft_injective.preimage_image]
  exact ⟨hO, by rintro ⟨t, -, ht⟩; exact absurd ht (lft_ne_rgt t)⟩

/-- The open set `{1*} ∪ (1 - r, 1)`. -/
def nbhdRgt (r : ℝ) : Set Telophase := insert rgt (lft '' {t : I | 1 - r < t.val ∧ t.val < 1})

theorem isOpen_nbhdRgt {r : ℝ} (hr : 0 < r) : IsOpen (nbhdRgt r) := by
  rw [isOpen_iff]
  refine ⟨?_, fun _ ↦ ⟨1 - r, by linarith, fun t h1 h2 ↦ Or.inr ⟨t, ⟨h1, h2⟩, rfl⟩⟩⟩
  have : lft ⁻¹' nbhdRgt r = {t : I | 1 - r < t.val ∧ t.val < 1} := by
    ext t
    constructor
    · rintro (h | ⟨u, hu, h⟩)
      · exact absurd h (lft_ne_rgt t)
      · rwa [← lft_injective h]
    · intro h; exact Or.inr ⟨t, h, rfl⟩
  rw [this]
  exact (isOpen_lt continuous_const continuous_subtypeVal).inter
    (isOpen_lt continuous_subtypeVal continuous_const)

/-- S000065 has P000110. -/
@[pibase_trait]
theorem developableSpace : DevelopableSpace Telophase := by
  let r : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hr : ∀ n, 0 < r n := fun n ↦ by positivity
  let 𝒰 : ℕ → Set (Set Telophase) := fun n ↦
    {U | ∃ c : ℝ, U = lft '' {t : I | |t.val - c| < r n}} ∪ {nbhdRgt (r n)}
  have hmem : ∀ n t, lft t ∈ lft '' {u : I | |u.val - t.val| < r n} := fun n t ↦
    ⟨t, by simpa using hr n, rfl⟩
  have hopen : ∀ n, ∀ U ∈ 𝒰 n, IsOpen U := by
    intro n U hU
    rcases hU with ⟨c, rfl⟩ | rfl
    · refine isOpen_lft_image ?_
      exact isOpen_lt (by fun_prop) continuous_const
    · exact isOpen_nbhdRgt (hr n)
  refine ⟨𝒰, fun n ↦ ⟨hopen n, ?_⟩, fun x ↦ ?_⟩
  · refine eq_univ_of_forall fun x ↦ ?_
    rcases cases_pt x with ⟨t, rfl⟩ | rfl
    · exact ⟨_, Or.inl ⟨t, rfl⟩, hmem n t⟩
    · exact ⟨_, Or.inr rfl, Or.inl rfl⟩
  · rw [Filter.hasBasis_iff]
    intro s
    constructor
    · intro hs
      rcases cases_pt x with ⟨t, rfl⟩ | rfl
      · have h1 : lft ⁻¹' s ∈ 𝓝 t := continuous_lft.continuousAt.preimage_mem_nhds hs
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h1
        obtain ⟨n, hn⟩ : ∃ n : ℕ, r n < (if t.val < 1 then min (ε / 2) (1 - t.val) else ε / 2) := by
          have : 0 < (if t.val < 1 then min (ε / 2) (1 - t.val) else ε / 2) := by
            split_ifs with h
            · exact lt_min (by linarith) (by linarith)
            · linarith
          exact exists_nat_one_div_lt this
        refine ⟨n, trivial, ?_⟩
        rintro y ⟨U, ⟨hU, hxU⟩, hyU⟩
        rcases hU with ⟨c, rfl⟩ | rfl
        · obtain ⟨u, hu, rfl⟩ := hyU
          obtain ⟨t', ht', ht'e⟩ := hxU
          have := lft_injective ht'e
          subst this
          have hn' : r n < ε / 2 := by
            split_ifs at hn with h
            · exact lt_of_lt_of_le hn (min_le_left _ _)
            · exact hn
          apply hball
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
          have h2 := abs_sub_lt_iff.1 (show |u.val - c| < r n from hu)
          have h3 := abs_sub_lt_iff.1 (show |t'.val - c| < r n from ht')
          rw [abs_lt]
          constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
        · exfalso
          rcases hxU with h | ⟨u, ⟨hu1, hu2⟩, h⟩
          · exact lft_ne_rgt t h
          · have := lft_injective h
            subst this
            rw [if_pos hu2] at hn
            have := lt_of_lt_of_le hn (min_le_right _ _)
            linarith
      · obtain ⟨O, hOs, hO, hrO⟩ := mem_nhds_iff.1 hs
        obtain ⟨a, ha, h3⟩ := ((isOpen_iff _).1 hO).2 hrO
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < 1 - a by linarith)
        refine ⟨n, trivial, ?_⟩
        rintro y ⟨U, ⟨hU, hxU⟩, hyU⟩
        apply hOs
        rcases hU with ⟨c, rfl⟩ | rfl
        · obtain ⟨u, -, h⟩ := hxU
          exact absurd h (lft_ne_rgt u)
        · rcases hyU with rfl | ⟨u, ⟨hu1, hu2⟩, rfl⟩
          · exact hrO
          · exact h3 u (by simp only [r] at hn hu1; linarith) hu2
    · rintro ⟨n, -, hn⟩
      obtain ⟨U, hU, hxU⟩ : ∃ U ∈ 𝒰 n, x ∈ U := by
        have : x ∈ ⋃₀ 𝒰 n := eq_univ_iff_forall.1 (show ⋃₀ 𝒰 n = univ from by
          refine eq_univ_of_forall fun x ↦ ?_
          rcases cases_pt x with ⟨t, rfl⟩ | rfl
          · exact ⟨_, Or.inl ⟨t, rfl⟩, hmem n t⟩
          · exact ⟨_, Or.inr rfl, Or.inl rfl⟩) x
        exact this
      exact Filter.mem_of_superset ((hopen n U hU).mem_nhds hxU)
        (fun y hy ↦ hn ⟨U, ⟨hU, hxU⟩, hy⟩)


/-- S000065 has P000068 false. -/
@[pibase_trait]
theorem not_rothbergerSpace : ¬RothbergerSpace Telophase :=
  not_rothbergerSpace_of_Icc_subset_range ⟨fun x ↦ (pr x : ℝ), continuous_subtypeVal.comp
    continuous_pr⟩ fun y hy ↦ ⟨lft ⟨y, hy⟩, rfl⟩





/-- `[0, b) ≃ₜ [0, ∞)`. -/
noncomputable def icoHomeo (b : ℝ) (hb : 0 < b) : Ico (0 : ℝ) b ≃ₜ Ici (0 : ℝ) where
  toFun x := ⟨x.1 / (b - x.1), div_nonneg x.2.1 (sub_pos.2 x.2.2).le⟩
  invFun y := ⟨b * y.1 / (1 + y.1), by have := y.2; simp only [mem_Ici] at this; positivity, by
    have := y.2; simp only [mem_Ici] at this
    rw [div_lt_iff₀ (by linarith)]; nlinarith⟩
  left_inv x := by
    obtain ⟨x, hx0, hxb⟩ := x
    have h1 : 0 < b - x := sub_pos.2 hxb
    apply Subtype.ext
    simp only
    field_simp
    ring
  right_inv y := by
    obtain ⟨y, hy⟩ := y
    simp only [mem_Ici] at hy
    have h1 : 0 < 1 + y := by linarith
    apply Subtype.ext
    simp only
    have : b - b * y / (1 + y) = b / (1 + y) := by field_simp; ring
    rw [this]
    field_simp
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_subtypeVal.div
      (continuous_const.sub continuous_subtypeVal) fun x ↦ (sub_pos.2 x.2.2).ne') _
  continuous_invFun := by
    refine Continuous.subtype_mk ((continuous_const.mul continuous_subtypeVal).div
      (continuous_const.add continuous_subtypeVal) fun y ↦ ?_) _
    have := y.2; simp only [mem_Ici] at this
    show (1 : ℝ) + y.1 ≠ 0
    linarith

/-- A homeomorphism `U ≃ₜ [0, b)` built from a continuous map and a continuous inverse. -/
def homeoOfInv {X : Type*} [TopologicalSpace X] (U : Set X) (b : ℝ) (φ : X → ℝ)
    (hφ : Continuous φ) (ψ : ℝ → X) (hψ : Continuous ψ) (hU : ∀ x ∈ U, φ x ∈ Ico 0 b)
    (hψU : ∀ y ∈ Ico 0 b, ψ y ∈ U) (h1 : ∀ x ∈ U, ψ (φ x) = x)
    (h2 : ∀ y ∈ Ico 0 b, φ (ψ y) = y) : U ≃ₜ Ico (0 : ℝ) b where
  toFun x := ⟨φ x, hU x x.2⟩
  invFun y := ⟨ψ y, hψU y y.2⟩
  left_inv x := Subtype.ext (h1 x x.2)
  right_inv y := Subtype.ext (h2 y y.2)
  continuous_toFun := (hφ.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (hψ.comp continuous_subtypeVal).subtype_mk _

/-- S000065 has P000241. -/
@[pibase_trait]
theorem locallyEuclideanHalfLine : LocallyEuclideanHalfLine Telophase := by
  refine ⟨fun x ↦ ?_⟩
  have hpr : Continuous fun x : Telophase ↦ (pr x : ℝ) := continuous_subtypeVal.comp continuous_pr
  have hproj : Continuous fun y : ℝ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one y : I) :=
    continuous_projIcc
  have hproj' : ∀ y ∈ Icc (0 : ℝ) 1, ((Set.projIcc (0 : ℝ) 1 zero_le_one y : I) : ℝ) = y :=
    fun y hy ↦ by rw [Set.projIcc_of_mem _ hy]
  have key : ∀ (U : Set Telophase) (b : ℝ) (hb : 0 < b), U ∈ 𝓝 x → Nonempty (U ≃ₜ Ico 0 b) →
      ∃ U ∈ 𝓝 x, Nonempty (U ≃ₜ Ici (0 : ℝ)) := fun U b hb hU ⟨E⟩ ↦
    ⟨U, hU, ⟨E.trans (icoHomeo b hb)⟩⟩
  rcases cases_pt x with ⟨t, rfl⟩ | rfl
  · by_cases ht : t.val < 3 / 4
    · refine key (lft '' {s : I | s.val < 3 / 4}) (3 / 4) (by norm_num) ?_ ⟨homeoOfInv _ _
        (fun x ↦ (pr x : ℝ)) hpr (fun y ↦ lft (Set.projIcc (0 : ℝ) 1 zero_le_one y))
        (continuous_lft.comp hproj) ?_ ?_ ?_ ?_⟩
      · exact (isOpen_lft_image (isOpen_lt continuous_subtypeVal continuous_const)).mem_nhds
          ⟨t, ht, rfl⟩
      · rintro _ ⟨s, hs, rfl⟩
        exact ⟨s.2.1, hs⟩
      · rintro y ⟨hy0, hy1⟩
        exact ⟨_, by rw [mem_setOf_eq, hproj' y ⟨hy0, by linarith⟩]; exact hy1, rfl⟩
      · rintro _ ⟨s, hs, rfl⟩
        simp
      · intro y hy
        simp [hproj' y ⟨hy.1, by linarith [hy.2]⟩]
    · have ht' : 1 / 2 < t.val := by linarith
      refine key (lft '' {s : I | 1 / 2 < s.val}) (1 / 2) (by norm_num) ?_ ⟨homeoOfInv _ _
        (fun x ↦ 1 - (pr x : ℝ)) (continuous_const.sub hpr)
        (fun y ↦ lft (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - y)))
        (continuous_lft.comp (hproj.comp (continuous_const.sub continuous_id))) ?_ ?_ ?_ ?_⟩
      · exact (isOpen_lft_image (isOpen_lt continuous_const continuous_subtypeVal)).mem_nhds
          ⟨t, ht', rfl⟩
      · rintro _ ⟨s, hs, rfl⟩
        have := s.2.2
        have hs' : (1 / 2 : ℝ) < s.val := hs
        exact ⟨by simp; exact this, by simp; linarith⟩
      · rintro y ⟨hy0, hy1⟩
        refine ⟨_, ?_, rfl⟩
        rw [mem_setOf_eq, hproj' (1 - y) ⟨by linarith, by linarith⟩]
        linarith
      · rintro _ ⟨s, hs, rfl⟩
        have : (1 : ℝ) - (1 - s.val) = s.val := by ring
        simp [this]
      · intro y hy
        simp [hproj' (1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩]
  · refine key (nbhdRgt (1 / 2)) (1 / 2) (by norm_num)
      ((isOpen_nbhdRgt (by norm_num)).mem_nhds (Or.inl rfl)) ⟨homeoOfInv _ _
        (fun x ↦ 1 - (pr x : ℝ)) (continuous_const.sub hpr)
        (fun y ↦ grt (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - y)))
        (continuous_grt.comp (hproj.comp (continuous_const.sub continuous_id))) ?_ ?_ ?_ ?_⟩
    · rintro _ (rfl | ⟨s, ⟨hs1, hs2⟩, rfl⟩)
      · simp
      · simp only [pr_lft]
        constructor <;> linarith
    · rintro y ⟨hy0, hy1⟩
      by_cases hy : y = 0
      · subst hy
        left
        have : (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 0) : I) = 1 := by
          apply Subtype.ext
          rw [sub_zero, hproj' 1 ⟨zero_le_one, le_rfl⟩]
          rfl
        simp [this, grt_one]
      · have hy' : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy)
        have h1 : (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - y) : I) ≠ 1 := fun h ↦ by
          have := congrArg Subtype.val h
          rw [hproj' (1 - y) ⟨by linarith, by linarith⟩] at this
          simp at this
          linarith
        rw [grt_of_ne h1]
        right
        refine ⟨_, ⟨?_, ?_⟩, rfl⟩
        · rw [hproj' (1 - y) ⟨by linarith, by linarith⟩]; linarith
        · rw [hproj' (1 - y) ⟨by linarith, by linarith⟩]; linarith
    · rintro _ (rfl | ⟨s, ⟨hs1, hs2⟩, rfl⟩)
      · have : (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - (1 - ((pr rgt : I) : ℝ))) : I) = 1 := by
          apply Subtype.ext
          simp
        simp [this, grt_one]
      · have : (1 : ℝ) - (1 - s.val) = s.val := by ring
        have h1 : s ≠ 1 := fun h ↦ by simp [h] at hs2
        simp only [pr_lft, this]
        simp [grt_of_ne h1]
    · intro y hy
      by_cases hy0 : y = 0
      · subst hy0
        have : (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 0) : I) = 1 := by
          apply Subtype.ext
          rw [sub_zero, hproj' 1 ⟨zero_le_one, le_rfl⟩]
          rfl
        simp [this, grt_one]
      · have hy' : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
        have h1 : (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - y) : I) ≠ 1 := fun h ↦ by
          have := congrArg Subtype.val h
          rw [hproj' (1 - y) ⟨by linarith [hy.2], by linarith⟩] at this
          simp at this
          linarith
        rw [grt_of_ne h1]
        simp [hproj' (1 - y) ⟨by linarith [hy.2], by linarith⟩]


section LocallyEuclidean

open Metric

theorem isPreconnected_ball_diff_center {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : 1 < Module.rank ℝ E) (c : E) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball c r \ {c}) := by
  have h1 : IsPreconnected ({0}ᶜ : Set E) :=
    (isConnected_compl_singleton_of_one_lt_rank h 0).isPreconnected
  have h2 := h1.image (OpenPartialHomeomorph.univBall c r)
    (OpenPartialHomeomorph.continuous_univBall c r).continuousOn
  convert h2 using 1
  have hb := (OpenPartialHomeomorph.univBall (E := E) c r).bijOn
  rw [OpenPartialHomeomorph.univBall_source, OpenPartialHomeomorph.univBall_target c hr] at hb
  ext y
  constructor
  · rintro ⟨hy, hyc⟩
    obtain ⟨x, -, rfl⟩ := hb.surjOn hy
    refine ⟨x, ?_, rfl⟩
    rintro (rfl : x = 0)
    exact hyc (OpenPartialHomeomorph.univBall_apply_zero c r)
  · rintro ⟨x, hx, rfl⟩
    refine ⟨hb.mapsTo (mem_univ x), fun h' ↦ hx ?_⟩
    have := hb.injOn (mem_univ x) (mem_univ 0)
      (h'.trans (OpenPartialHomeomorph.univBall_apply_zero c r).symm)
    exact this

theorem no_embedding_Ioc (n : ℕ) {c : ℝ} (hc : c < 1) (Θ : Ioc c 1 → (Fin n → ℝ))
    (hΘ : Topology.IsEmbedding Θ) (hopen : IsOpen (range Θ)) : False := by
  have hm : (c + 1) / 2 ∈ Ioc c 1 := ⟨by linarith, by linarith⟩
  have h1 : (1 : ℝ) ∈ Ioc c 1 := ⟨hc, le_rfl⟩
  rcases n with _ | _ | n
  · have : Subsingleton (Fin 0 → ℝ) := inferInstance
    have := hΘ.injective (Subsingleton.elim (Θ ⟨_, hm⟩) (Θ ⟨_, h1⟩))
    have := congrArg Subtype.val this
    simp at this
    linarith
  · let e1 : (Fin 1 → ℝ) ≃ₜ ℝ := Homeomorph.funUnique (Fin 1) ℝ
    let θ : Ioc c 1 → ℝ := e1 ∘ Θ
    have hθ : Topology.IsEmbedding θ := e1.isEmbedding.comp hΘ
    have hθo : IsOpen (range θ) := by
      have : range θ = e1 '' range Θ := (range_comp _ _)
      rw [this]
      exact e1.isOpenMap _ hopen
    set x1 : Ioc c 1 := ⟨1, h1⟩ with hx1
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hθo (θ x1) ⟨x1, rfl⟩
    have hy1 : θ x1 - ε / 2 ∈ range θ := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hy2 : θ x1 + ε / 2 ∈ range θ := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    obtain ⟨s1, hs1⟩ := hy1
    obtain ⟨s2, hs2⟩ := hy2
    set S : Set (Ioc c 1) := {s | s.1 < 1} with hS
    have hSpre : IsPreconnected S := by
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      have : Subtype.val '' S = Ioo c 1 := by
        ext x
        constructor
        · rintro ⟨s, hs, rfl⟩
          exact ⟨s.2.1, hs⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨x, h1, h2.le⟩, h2, rfl⟩
      rw [this]
      exact isPreconnected_Ioo
    have hord := isPreconnected_iff_ordConnected.1 (hSpre.image θ hθ.continuous.continuousOn)
    have hne1 : ∀ s : Ioc c 1, θ s ≠ θ x1 → s ∈ S := fun s hs ↦ by
      refine lt_of_le_of_ne s.2.2 fun h ↦ hs ?_
      congr 1
      exact Subtype.ext h
    have m1 : θ s1 ∈ θ '' S := ⟨s1, hne1 s1 (by rw [hs1]; linarith), rfl⟩
    have m2 : θ s2 ∈ θ '' S := ⟨s2, hne1 s2 (by rw [hs2]; linarith), rfl⟩
    obtain ⟨s, hsS, hs⟩ := hord.out m1 m2
      (show θ x1 ∈ Icc (θ s1) (θ s2) from ⟨by rw [hs1]; linarith, by rw [hs2]; linarith⟩)
    have := hθ.injective hs
    have h3 : s.1 = 1 := congrArg Subtype.val this
    have h4 : s.1 < 1 := hsS
    linarith
  · set m : Ioc c 1 := ⟨(c + 1) / 2, hm⟩ with hmdef
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen (Θ m) ⟨m, rfl⟩
    have hrank : 1 < Module.rank ℝ (Fin (n + 1 + 1) → ℝ) := by
      rw [rank_fin_fun]
      exact_mod_cast (by omega : 1 < n + 1 + 1)
    have hD := isPreconnected_ball_diff_center hrank (Θ m) hρ
    set D := ball (Θ m) ρ \ {Θ m} with hDdef
    set S : Set (Ioc c 1) := Θ ⁻¹' D with hSdef
    have hΘS : Θ '' S = D := image_preimage_eq_of_subset (fun y hy ↦ hball hy.1)
    have hSpre : IsPreconnected S := hΘ.isInducing.isPreconnected_image.1 (hΘS ▸ hD)
    have hvpre : IsPreconnected (Subtype.val '' S) :=
      hSpre.image _ continuous_subtypeVal.continuousOn
    have hord := isPreconnected_iff_ordConnected.1 hvpre
    obtain ⟨δ, hδ, hδb⟩ := Metric.continuous_iff.1 hΘ.continuous m ρ hρ
    set η := min (δ / 2) ((1 - c) / 4) with hηdef
    have hη : 0 < η := lt_min (by linarith) (by linarith)
    have hη1 : η ≤ δ / 2 := min_le_left _ _
    have hη2 : η ≤ (1 - c) / 4 := min_le_right _ _
    have key : ∀ s : Ioc c 1, s ≠ m → dist s m < δ → s ∈ S := fun s hsm hd ↦
      ⟨hδb s hd, fun h ↦ hsm (hΘ.injective h)⟩
    let s1 : Ioc c 1 := ⟨(c + 1) / 2 - η, by linarith, by linarith⟩
    let s2 : Ioc c 1 := ⟨(c + 1) / 2 + η, by linarith, by linarith⟩
    have hs1 : s1 ∈ S := key s1 (fun h ↦ by
      have := congrArg Subtype.val h
      simp [s1, hmdef] at this
      linarith) (by
      rw [Subtype.dist_eq, Real.dist_eq]
      simp only [s1, hmdef]
      rw [abs_lt]; constructor <;> linarith)
    have hs2 : s2 ∈ S := key s2 (fun h ↦ by
      have := congrArg Subtype.val h
      simp [s2, hmdef] at this
      linarith) (by
      rw [Subtype.dist_eq, Real.dist_eq]
      simp only [s2, hmdef]
      rw [abs_lt]; constructor <;> linarith)
    obtain ⟨s, hsS, hs⟩ := hord.out ⟨s1, hs1, rfl⟩ ⟨s2, hs2, rfl⟩
      (show (c + 1) / 2 ∈ Icc ((c + 1) / 2 - η) ((c + 1) / 2 + η) from
        ⟨by linarith, by linarith⟩)
    have hsm : s = m := Subtype.ext hs
    rw [hsm] at hsS
    exact hsS.2 rfl

end LocallyEuclidean

theorem pr_grt (t : I) : pr (grt t) = t := by
  by_cases ht : t = 1
  · subst ht; simp [grt_one]
  · simp [grt_of_ne ht]

/-- S000065 has P000122 false. -/
@[pibase_trait]
theorem not_locallyEuclideanSpace : ¬LocallyEuclideanSpace Telophase := by
  rintro ⟨h⟩
  obtain ⟨n, U, V, hU, hV, ⟨e⟩⟩ := h rgt
  obtain ⟨O, hOU, hO, hrO⟩ := mem_nhds_iff.1 hU
  obtain ⟨a, ha, h3⟩ := ((isOpen_iff _).1 hO).2 hrO
  set c : ℝ := max a 0 with hc
  have hc1 : c < 1 := max_lt ha one_pos
  have hc0 : 0 ≤ c := le_max_right _ _
  have hac : a ≤ c := le_max_left _ _
  have hproj : Continuous fun y : ℝ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one y : I) :=
    continuous_projIcc
  let β : Ioc c 1 → Telophase := fun s ↦ grt (Set.projIcc (0 : ℝ) 1 zero_le_one s.1)
  have hβc : Continuous β := continuous_grt.comp (hproj.comp continuous_subtypeVal)
  have hproj' : ∀ s : Ioc c 1, ((Set.projIcc (0 : ℝ) 1 zero_le_one s.1 : I) : ℝ) = s.1 :=
    fun s ↦ by rw [Set.projIcc_of_mem _ ⟨hc0.trans s.2.1.le, s.2.2⟩]
  have hβpr : ∀ s, ((pr (β s) : I) : ℝ) = s.1 := fun s ↦ by
    simp only [β, pr_grt]
    exact hproj' s
  have hprc : Continuous fun x : Telophase ↦ (pr x : ℝ) := continuous_subtypeVal.comp continuous_pr
  have hβind : Topology.IsInducing β := by
    refine Topology.IsInducing.of_comp hβc hprc ?_
    have : (fun x : Telophase ↦ (pr x : ℝ)) ∘ β = Subtype.val := funext hβpr
    rw [this]
    exact Topology.IsInducing.subtypeVal
  have hrange : range β = nbhdRgt (1 - c) := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      by_cases hs : s.1 = 1
      · left
        have : (Set.projIcc (0 : ℝ) 1 zero_le_one s.1 : I) = 1 := Subtype.ext (by
          rw [hproj' s, hs]; rfl)
        simp only [β, this, grt_one]
      · right
        have hs1 : s.1 < 1 := lt_of_le_of_ne s.2.2 hs
        have hne : (Set.projIcc (0 : ℝ) 1 zero_le_one s.1 : I) ≠ 1 := fun h ↦ by
          have := congrArg Subtype.val h
          rw [hproj' s] at this
          exact hs this
        refine ⟨Set.projIcc (0 : ℝ) 1 zero_le_one s.1, ⟨?_, ?_⟩, ?_⟩
        · show 1 - (1 - c) < ((Set.projIcc (0 : ℝ) 1 zero_le_one s.1 : I) : ℝ)
          rw [hproj' s]; linarith [s.2.1]
        · show ((Set.projIcc (0 : ℝ) 1 zero_le_one s.1 : I) : ℝ) < 1
          rw [hproj' s]; exact hs1
        · simp only [β, grt_of_ne hne]
    · rintro (rfl | ⟨t, ⟨ht1, ht2⟩, rfl⟩)
      · refine ⟨⟨1, hc1, le_rfl⟩, ?_⟩
        have : (Set.projIcc (0 : ℝ) 1 zero_le_one 1 : I) = 1 := Subtype.ext (by
          rw [Set.projIcc_of_mem _ ⟨zero_le_one, le_rfl⟩]; rfl)
        simp only [β, this, grt_one]
      · have ht1' : c < t.val := by
          have : 1 - (1 - c) < t.val := ht1
          linarith
        refine ⟨⟨t.val, ht1', t.2.2⟩, ?_⟩
        have hne : t ≠ 1 := fun h ↦ by simp [h] at ht2
        have : (Set.projIcc (0 : ℝ) 1 zero_le_one t.val : I) = t := Set.projIcc_val _ _
        simp only [β, this, grt_of_ne hne]
  have hβO : ∀ s, β s ∈ O := fun s ↦ by
    have hmem : β s ∈ nbhdRgt (1 - c) := hrange ▸ ⟨s, rfl⟩
    rcases hmem with h | ⟨t, ⟨ht1, ht2⟩, ht⟩
    · rw [h]; exact hrO
    · rw [← ht]
      refine h3 t ?_ ht2
      have : 1 - (1 - c) < t.val := ht1
      linarith
  let β' : Ioc c 1 → U := fun s ↦ ⟨β s, hOU (hβO s)⟩
  have hβ'c : Continuous β' := hβc.subtype_mk _
  have hβ'ind : Topology.IsInducing β' :=
    Topology.IsInducing.of_comp hβ'c continuous_subtypeVal hβind
  let Θ : Ioc c 1 → (Fin n → ℝ) := fun s ↦ (e (β' s)).1
  have hΘind : Topology.IsInducing Θ :=
    (Topology.IsInducing.subtypeVal.comp e.isInducing).comp hβ'ind
  have hΘinj : Function.Injective Θ := fun s s' hss ↦ by
    have h1 : e (β' s) = e (β' s') := Subtype.ext hss
    have h2 := congrArg Subtype.val (e.injective h1)
    exact Subtype.ext (by rw [← hβpr s, ← hβpr s']; exact congrArg _ (congrArg pr h2))
  have hopen : IsOpen (range Θ) := by
    have hA : IsOpen (range β) := by rw [hrange]; exact isOpen_nbhdRgt (by linarith)
    have hW : IsOpen (Subtype.val ⁻¹' range β : Set U) := hA.preimage continuous_subtypeVal
    have := hV.isOpenMap_subtype_val _ (e.isOpenMap _ hW)
    convert this using 1
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨e (β' s), ⟨β' s, ⟨s, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, ⟨s, hs⟩, rfl⟩, rfl⟩
      refine ⟨s, ?_⟩
      have : β' s = u := Subtype.ext hs
      simp only [Θ, this]
  exact no_embedding_Ioc n hc1 Θ ⟨hΘind, hΘinj⟩ hopen

/-- The inclusion of `lft ⁻¹' S` into `S`. -/
def lftSub (S : Set Telophase) (y : lft ⁻¹' S) : S := ⟨lft y.1, y.2⟩

theorem continuous_lftSub (S : Set Telophase) : Continuous (lftSub S) :=
  (continuous_lft.comp continuous_subtypeVal).subtype_mk _

theorem lftSub_injective (S : Set Telophase) : Function.Injective (lftSub S) := fun y y' h ↦
  Subtype.ext (lft_injective (congrArg Subtype.val h))

theorem isOpenMap_lftSub (S : Set Telophase) : IsOpenMap (lftSub S) := by
  intro O hO
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
  have : lftSub S '' (Subtype.val ⁻¹' O') = Subtype.val ⁻¹' (lft '' O') := by
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨⟨t, ht⟩, h1, h2⟩
      have : lft t = x := congrArg Subtype.val h2
      exact ⟨t, h1, this⟩
    · rintro ⟨t, h1, rfl⟩
      exact ⟨⟨t, hx⟩, h1, rfl⟩
  rw [this]
  exact (isOpen_lft_image hO').preimage continuous_subtypeVal

theorem paracompact_core (S : Set Telophase) {ι : Type} (s : ι → Set S) (hs : ∀ i, IsOpen (s i))
    (hcov : ⋃ i, s i = univ) (c b₀ : ℝ) (hcb : c < b₀) (hrgt : rgt ∈ S → b₀ < 1)
    (Z : Bool → Set S) (hZ : ∀ b, IsOpen (Z b)) (hZs : ∀ b, ∃ i, Z b ⊆ s i)
    (hZc : ∀ x : S, (∃ t : I, t.val ≤ c ∧ x.1 = lft t) ∨ ∃ b, x ∈ Z b) :
    ∃ (β : Type) (t : β → Set S), (∀ b, IsOpen (t b)) ∧ ⋃ b, t b = univ ∧ LocallyFinite t ∧
      ∀ b, ∃ i, t b ⊆ s i := by
  classical
  let u : ι → Set (lft ⁻¹' S) := fun i ↦ lftSub S ⁻¹' s i
  have hu : ∀ i, IsOpen (u i) := fun i ↦ (hs i).preimage (continuous_lftSub S)
  let K : Set (lft ⁻¹' S) := {y | y.1.val ≤ c}
  have hK : IsClosed K := isClosed_le (continuous_subtypeVal.comp continuous_subtypeVal)
    continuous_const
  have hKu : K ⊆ ⋃ i, u i := fun y _ ↦ by
    have : lftSub S y ∈ ⋃ i, s i := hcov ▸ mem_univ _
    simpa [u] using this
  obtain ⟨v, hvo, hvK, hvf, hvu⟩ := precise_refinement_set hK u hu hKu
  let H : Set Telophase := lft '' {t : I | t.val < b₀}
  have hH : IsOpen H := isOpen_lft_image (isOpen_lt continuous_subtypeVal continuous_const)
  let w : ι → Set S := fun i ↦ lftSub S '' (v i) ∩ Subtype.val ⁻¹' H
  refine ⟨ι ⊕ Bool, Sum.elim w Z, ?_, ?_, ?_, ?_⟩
  · rintro (i | b)
    · exact ((isOpenMap_lftSub S) _ (hvo i)).inter (hH.preimage continuous_subtypeVal)
    · exact hZ b
  · refine eq_univ_of_forall fun x ↦ ?_
    rcases hZc x with ⟨t, ht, hx⟩ | ⟨b, hb⟩
    · have hxJ : t ∈ lft ⁻¹' S := by
        have := x.2
        rw [hx] at this
        exact this
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hvK (show (⟨t, hxJ⟩ : lft ⁻¹' S) ∈ K from ht))
      refine mem_iUnion.2 ⟨Sum.inl i, ⟨⟨t, hxJ⟩, hi, Subtype.ext hx.symm⟩, ?_⟩
      exact ⟨t, by show t.val < b₀; linarith, hx.symm⟩
    · exact mem_iUnion.2 ⟨Sum.inr b, hb⟩
  · intro x
    by_cases hx : x.1 = rgt
    · have hxS : rgt ∈ S := hx ▸ x.2
      have hb1 := hrgt hxS
      have hopen : IsOpen (Subtype.val ⁻¹' nbhdRgt (1 - b₀) : Set S) :=
        (isOpen_nbhdRgt (by linarith)).preimage continuous_subtypeVal
      refine ⟨_, hopen.mem_nhds (show x.1 ∈ nbhdRgt (1 - b₀) from Or.inl hx), ?_⟩
      refine (Set.finite_range (Sum.inr : Bool → ι ⊕ Bool)).subset ?_
      rintro (i | b) ⟨y, hy1, hyN⟩
      · exfalso
        obtain ⟨⟨z, -, hz⟩, ⟨t, ht, hty⟩⟩ := hy1
        rcases (show y.1 ∈ nbhdRgt (1 - b₀) from hyN) with h | ⟨t', ⟨h1, h2⟩, h3⟩
        · exact lft_ne_rgt t (hty.trans h)
        · have := lft_injective (hty.trans h3.symm)
          subst this
          have : (b₀ : ℝ) < t.val := by simpa using h1
          have ht' : t.val < b₀ := ht
          linarith
      · exact ⟨b, rfl⟩
    · obtain ⟨t, ht⟩ := (cases_pt x.1).resolve_right hx
      have hxJ : t ∈ lft ⁻¹' S := by
        have := x.2
        rw [ht] at this
        exact this
      have hxe : x = lftSub S ⟨t, hxJ⟩ := Subtype.ext ht
      obtain ⟨N, hN, hNf⟩ := hvf ⟨t, hxJ⟩
      obtain ⟨N', hN'N, hN'o, hN'x⟩ := mem_nhds_iff.1 hN
      refine ⟨lftSub S '' N', (isOpenMap_lftSub S _ hN'o).mem_nhds ⟨_, hN'x, hxe.symm⟩, ?_⟩
      refine ((hNf.image Sum.inl).union (Set.finite_range (Sum.inr : Bool → ι ⊕ Bool))).subset ?_
      rintro (i | b) ⟨y, hyw, ⟨y', hy'N, rfl⟩⟩
      · left
        refine ⟨i, ?_, rfl⟩
        obtain ⟨⟨z, hz, hzy⟩, -⟩ := hyw
        have := lftSub_injective S hzy
        subst this
        exact ⟨z, hz, hN'N hy'N⟩
      · right
        exact ⟨b, rfl⟩
  · rintro (i | b)
    · refine ⟨i, ?_⟩
      rintro _ ⟨⟨z, hz, rfl⟩, -⟩
      exact hvu i hz
    · exact hZs b

/-- S000065 has P000216. -/
@[pibase_trait]
theorem hereditarilyParacompactSpace : HereditarilyParacompactSpace Telophase := by
  refine ⟨fun S ↦ ⟨fun ι s hs hcov ↦ ?_⟩⟩
  by_cases hι : Nonempty ι
  swap
  · have hS : IsEmpty S := ⟨fun x ↦ by
      have : x ∈ ⋃ i, s i := hcov ▸ mem_univ x
      obtain ⟨i, -⟩ := mem_iUnion.1 this
      exact hι ⟨i⟩⟩
    refine ⟨PEmpty, fun b ↦ b.elim, fun b ↦ b.elim, ?_, locallyFinite_of_finite _,
      fun b ↦ b.elim⟩
    rw [univ_eq_empty_iff.2 hS]
    simp
  obtain ⟨i0⟩ := hι
  by_cases hr : rgt ∈ S
  · have hx0 : (⟨rgt, hr⟩ : S) ∈ ⋃ i, s i := hcov ▸ mem_univ _
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 hx0
    obtain ⟨O₀, hO₀, hsO₀⟩ := isOpen_induced_iff.1 (hs i₀)
    have hrO : rgt ∈ O₀ := by
      have : (⟨rgt, hr⟩ : S) ∈ Subtype.val ⁻¹' O₀ := hsO₀ ▸ hi₀
      exact this
    obtain ⟨a, ha, h3⟩ := ((isOpen_iff _).1 hO₀).2 hrO
    have hmem0 : ∀ x : S, ∀ t : I, x.1 = lft t → a < t.val → t.val < 1 → x ∈ s i₀ := by
      intro x t hxt h1 h2
      rw [← hsO₀]
      show x.1 ∈ O₀
      rw [hxt]
      exact h3 t h1 h2
    have hx00 : ∀ x : S, x.1 = rgt → x ∈ s i₀ := fun x hx ↦ by
      rw [← hsO₀]
      show x.1 ∈ O₀
      rw [hx]
      exact hrO
    by_cases h1 : lft 1 ∈ S
    · have hx1 : (⟨lft 1, h1⟩ : S) ∈ ⋃ i, s i := hcov ▸ mem_univ _
      obtain ⟨i₁, hi₁⟩ := mem_iUnion.1 hx1
      refine paracompact_core S s hs hcov a ((a + 1) / 2) (by linarith) (fun _ ↦ by linarith)
        (fun b ↦ cond b (s i₁) (s i₀)) (fun b ↦ by cases b <;> simp [hs]) (fun b ↦ ?_) fun x ↦ ?_
      · cases b
        · exact ⟨i₀, subset_rfl⟩
        · exact ⟨i₁, subset_rfl⟩
      · rcases cases_pt x.1 with ⟨t, ht⟩ | ht
        · by_cases hta : t.val ≤ a
          · exact Or.inl ⟨t, hta, ht⟩
          · right
            by_cases ht1 : t.val < 1
            · exact ⟨false, hmem0 x t ht (not_le.1 hta) ht1⟩
            · have : t = 1 := Subtype.ext (le_antisymm t.2.2 (not_lt.1 ht1))
              subst this
              exact ⟨true, by
                have : x = ⟨lft 1, h1⟩ := Subtype.ext ht
                rw [this]; exact hi₁⟩
        · exact Or.inr ⟨false, hx00 x ht⟩
    · refine paracompact_core S s hs hcov a ((a + 1) / 2) (by linarith) (fun _ ↦ by linarith)
        (fun b ↦ cond b ∅ (s i₀)) (fun b ↦ by cases b <;> simp [hs]) (fun b ↦ ?_) fun x ↦ ?_
      · cases b
        · exact ⟨i₀, subset_rfl⟩
        · exact ⟨i0, empty_subset _⟩
      · rcases cases_pt x.1 with ⟨t, ht⟩ | ht
        · by_cases hta : t.val ≤ a
          · exact Or.inl ⟨t, hta, ht⟩
          · right
            by_cases ht1 : t.val < 1
            · exact ⟨false, hmem0 x t ht (not_le.1 hta) ht1⟩
            · have : t = 1 := Subtype.ext (le_antisymm t.2.2 (not_lt.1 ht1))
              subst this
              exact absurd (ht ▸ x.2) h1
        · exact Or.inr ⟨false, hx00 x ht⟩
  · refine paracompact_core S s hs hcov 1 2 (by norm_num) (fun h ↦ absurd h hr) (fun _ ↦ ∅)
      (fun _ ↦ isOpen_empty) (fun _ ↦ ⟨i0, empty_subset _⟩) fun x ↦ Or.inl ?_
    have hx := x.2
    rcases cases_pt x.1 with ⟨t, ht⟩ | ht
    · exact ⟨t, t.2.2, ht⟩
    · exact absurd (ht ▸ hx) hr


end PiBase.Telophase
