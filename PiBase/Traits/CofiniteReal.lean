module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.HasCofiniteTopology
public import PiBase.Properties.StronglyChoquetSpace
public import PiBase.Properties.HasGDeltaPoints
public import PiBase.Properties.HasCountableNetwork
public import PiBase.Properties.StrategicRothbergerSpace
public import PiBase.Properties.SymmetrizableSpace
public import PiBase.Properties.LocallyArcConnectedSpace
public import PiBase.Properties.ArcConnectedSpace
public import PiBase.Properties.CardinalityEqContinuum
public import PiBase.Properties.LocallyInjectivelyPathConnectedSpace
public import PiBase.Properties.InjectivelyPathConnectedSpace
public import PiBase.Spaces.CofiniteReal

/-!
# Traits of `CofiniteReal` (S000016)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace
open scoped Cardinal

namespace PiBase.CofiniteReal

/-! ### Basic API -/

theorem isOpen_iff' {s : Set CofiniteReal} : IsOpen s ↔ s = ∅ ∨ sᶜ.Finite := by
  rw [WithTopology.isOpen_iff]
  change (_ = ∅ ∨ _) ↔ _
  rw [← preimage_compl, WithTopology.preimage_toTopology, WithTopology.preimage_toTopology,
    image_eq_empty, finite_image_iff (WithTopology.ofTopology_injective _).injOn]

theorem isClosed_iff' {s : Set CofiniteReal} : IsClosed s ↔ s = univ ∨ s.Finite := by
  rw [← isOpen_compl_iff, isOpen_iff', compl_compl, compl_empty_iff]

instance : T1Space CofiniteReal := ⟨fun x ↦ isClosed_iff'.2 (Or.inr (finite_singleton x))⟩

theorem not_countable_univ : ¬(univ : Set CofiniteReal).Countable := fun h ↦
  Cardinal.not_countable_real <| by
    simpa [image_univ_of_surjective (WithTopology.ofTopology_surjective _)] using
      h.image WithTopology.ofTopology

/-- A map into `CofiniteReal` with closed fibers is continuous. -/
theorem continuous_of_isClosed_fiber {Y : Type*} [TopologicalSpace Y] {f : Y → CofiniteReal}
    (hf : ∀ z, IsClosed (f ⁻¹' {z})) : Continuous f := by
  refine continuous_iff_isClosed.2 fun C hC ↦ ?_
  rcases isClosed_iff'.1 hC with rfl | h
  · simp
  · rw [← biUnion_of_singleton C, preimage_iUnion₂]
    exact h.isClosed_biUnion fun z _ ↦ hf z

theorem continuous_of_injective {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    {f : Y → CofiniteReal} (hf : Function.Injective f) : Continuous f :=
  continuous_of_isClosed_fiber fun _ ↦ (subsingleton_singleton.preimage hf).isClosed

theorem exists_injective {U : Set CofiniteReal} (hU : Uᶜ.Finite) {x y : CofiniteReal}
    (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    ∃ f : unitInterval → CofiniteReal, Function.Injective f ∧ (∀ t, f t ∈ U) ∧
      f 0 = x ∧ f 1 = y := by
  classical
  set S : Set CofiniteReal := U \ {x, y}
  have hS : Sᶜ.Finite := by
    simpa [S, sdiff_eq, compl_inter] using hU.union (toFinite {x, y})
  have hcard : #CofiniteReal = 𝔠 := by
    rw [← Cardinal.mk_real]; exact Cardinal.mk_congr (WithTopology.equiv _ _)
  have : #unitInterval ≤ #S := by
    have h1 : #unitInterval = 𝔠 := Cardinal.mk_Icc_real zero_lt_one
    have h2 : #(Sᶜᶜ : Set CofiniteReal) = #CofiniteReal :=
      Cardinal.mk_compl_of_infinite _ (by
        rw [hcard]; exact (Cardinal.mk_set_lt_aleph0_iff.2 hS).trans Cardinal.aleph0_lt_continuum)
    rw [compl_compl] at h2
    rw [h1, h2, hcard]
  obtain ⟨g⟩ := Cardinal.le_def _ _ |>.1 this
  have hg : ∀ t, (g t : CofiniteReal) ∈ U ∧ (g t : CofiniteReal) ≠ x ∧ (g t : CofiniteReal) ≠ y :=
    fun t ↦ by
      have := (g t).2
      simp only [S, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or] at this
      exact this
  refine ⟨fun t ↦ if t = 0 then x else if t = 1 then y else g t, ?_, ?_, by simp, by simp⟩
  · intro a b h
    dsimp only at h
    split_ifs at h with ha0 ha1 hb0 hb1 hb0 hb1 hb0 hb1 <;>
      first
      | (subst_vars; rfl)
      | exact absurd h hxy
      | exact absurd h.symm hxy
      | exact absurd h (hg _).2.1
      | exact absurd h (hg _).2.2
      | exact absurd h.symm (hg _).2.1
      | exact absurd h.symm (hg _).2.2
      | exact g.injective (Subtype.ext h)
  · intro t
    dsimp only
    split_ifs
    exacts [hx, hy, (hg t).1]

/-- An injective path between two points of a cofinite subset. -/
theorem exists_injective_path {U : Set CofiniteReal} (hU : Uᶜ.Finite) {x y : U}
    (hxy : x ≠ y) : ∃ γ : Path x y, Function.Injective γ := by
  obtain ⟨f, hf, hfU, h0, h1⟩ :=
    exists_injective hU x.2 y.2 (fun h ↦ hxy (Subtype.ext h))
  refine ⟨⟨⟨fun t ↦ ⟨f t, hfU t⟩, (continuous_of_injective hf).subtype_mk _⟩, ?_, ?_⟩, ?_⟩
  · exact Subtype.ext h0
  · exact Subtype.ext h1
  · intro a b h
    exact hf (congrArg Subtype.val h :)

/-- No embedding of the unit interval. -/
theorem not_isEmbedding (γ : unitInterval → CofiniteReal) : ¬IsEmbedding γ := by
  intro hγ
  set s : Set unitInterval := {t | (t : ℝ) ≤ 1 / 2}
  have hs : IsClosed s := isClosed_le continuous_subtypeVal continuous_const
  obtain ⟨C, hC, hCs⟩ := hγ.isInducing.isClosed_iff.1 hs
  rcases isClosed_iff'.1 hC with rfl | hfin
  · have : (1 : unitInterval) ∈ s := by rw [← hCs]; trivial
    norm_num [s] at this
  · have hsfin : s.Finite := hCs ▸ hfin.preimage hγ.injective.injOn
    refine hsfin.not_infinite (infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ (⟨1 / (n + 2 : ℝ), by positivity, ?_⟩ : unitInterval)) ?_ ?_)
    · rw [div_le_one (by positivity)]; linarith
    · intro m n h
      have : (1 / (m + 2 : ℝ)) = 1 / (n + 2 : ℝ) := congrArg Subtype.val h
      rw [one_div, one_div, inv_inj] at this
      exact_mod_cast add_right_cancel this
    · intro n
      show 1 / (n + 2 : ℝ) ≤ 1 / 2
      gcongr
      linarith [n.cast_nonneg (α := ℝ)]

/-! ### Traits -/

/-- S000016 has P000038. -/
@[pibase_trait]
theorem injectivelyPathConnectedSpace : InjectivelyPathConnectedSpace CofiniteReal := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨f, hf, -, h0, h1⟩ := exists_injective (U := univ) (by simp) trivial trivial hxy
  exact ⟨⟨⟨f, continuous_of_injective hf⟩, h0, h1⟩, hf⟩

/-- S000016 has P000043. -/
@[pibase_trait]
theorem locallyInjectivelyPathConnectedSpace :
    LocallyInjectivelyPathConnectedSpace CofiniteReal := by
  refine ⟨isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) fun a u hau hu ↦
    ⟨u, ⟨hu, ⟨fun x y hxy ↦ ?_⟩⟩, hau, subset_rfl⟩⟩
  rcases isOpen_iff'.1 hu with rfl | hfin
  · exact x.2.elim
  · exact exists_injective_path hfin hxy

/-- S000016 has P000065. -/
@[pibase_trait]
theorem cardinalityEqContinuum : CardinalityEqContinuum CofiniteReal :=
  ⟨by rw [← Cardinal.mk_real]; exact Cardinal.mk_congr (WithTopology.equiv _ _)⟩

/-- S000016 has P000095 false. -/
@[pibase_trait]
theorem not_arcConnectedSpace : ¬ArcConnectedSpace CofiniteReal := by
  rintro ⟨h⟩
  obtain ⟨γ, hγ⟩ := h (WithTopology.toTopology _ 0) (WithTopology.toTopology _ 1)
    (by simp)
  exact not_isEmbedding γ hγ

/-- S000016 has P000096 false. -/
@[pibase_trait]
theorem not_locallyArcConnectedSpace : ¬LocallyArcConnectedSpace CofiniteReal := by
  rintro ⟨hB⟩
  obtain ⟨v, ⟨hvo, hv⟩, hxv, -⟩ :=
    hB.exists_subset_of_mem_open (mem_univ (WithTopology.toTopology _ 0)) isOpen_univ
  have hfin : vᶜ.Finite := (isOpen_iff'.1 hvo).resolve_left (nonempty_of_mem hxv).ne_empty
  have hinf : v.Infinite := fun h ↦ (h.union hfin).not_infinite (by
    rw [union_compl_self]; exact infinite_univ)
  obtain ⟨a, ha, b, hb, hab⟩ := hinf.nontrivial
  obtain ⟨γ, hγ⟩ := hv.exists_arc ⟨a, ha⟩ ⟨b, hb⟩ (by simpa using hab)
  exact not_isEmbedding _ (IsEmbedding.subtypeVal.comp hγ)

/-- S000016 has P000151. -/
@[pibase_trait]
theorem strategicRothbergerSpace : StrategicRothbergerSpace CofiniteReal := by
  classical
  let x₀ : CofiniteReal := WithTopology.toTopology _ 0
  let U₀ : Set (Set CofiniteReal) → Set CofiniteReal := fun 𝒰 ↦
    if h : ∃ V ∈ 𝒰, x₀ ∈ V then h.choose else ∅
  let enum : Set CofiniteReal → ℕ → CofiniteReal := fun F ↦
    if h : F.Countable ∧ F.Nonempty then (h.1.exists_eq_range h.2).choose else fun _ ↦ x₀
  let cover : Set (Set CofiniteReal) → CofiniteReal → Set (Set CofiniteReal) := fun 𝒰 z ↦
    if h : ∃ V ∈ 𝒰, z ∈ V then {h.choose} else ∅
  have hcover : ∀ 𝒰 z, cover 𝒰 z ⊆ 𝒰 ∧ (cover 𝒰 z).Subsingleton := fun 𝒰 z ↦ by
    simp only [cover]
    split_ifs with h
    · exact ⟨singleton_subset_iff.2 h.choose_spec.1, subsingleton_singleton⟩
    · exact ⟨empty_subset _, subsingleton_empty⟩
  have hex : ∀ 𝒰 : Set (Set CofiniteReal), IsOpenSetCover 𝒰 → ∀ z, ∃ V ∈ 𝒰, z ∈ V :=
    fun 𝒰 h𝒰 z ↦ by simpa using (h𝒰.2.symm ▸ mem_univ z : z ∈ ⋃₀ 𝒰)
  have hcover' : ∀ 𝒰 : Set (Set CofiniteReal), IsOpenSetCover 𝒰 → ∀ z, z ∈ ⋃₀ cover 𝒰 z :=
    fun 𝒰 h𝒰 z ↦ by
      simp only [cover, dite_eq_left (hex 𝒰 h𝒰 z)]
      simpa using (hex 𝒰 h𝒰 z).choose_spec.2
  let pt : (n : ℕ) → (Fin (n + 1) → Set (Set CofiniteReal)) → CofiniteReal := fun n h ↦
    if n = 0 then x₀ else enum (U₀ (h 0))ᶜ (n - 1)
  refine ⟨fun n h ↦ cover (h (Fin.last n)) (pt n h), fun n h ↦ hcover _ _, fun 𝒰 h𝒰 ↦ ?_⟩
  have key : ∀ n, cover (𝒰 n) (pt n fun i ↦ 𝒰 i) =
      cover (𝒰 n) (if n = 0 then x₀ else enum (U₀ (𝒰 0))ᶜ (n - 1)) := fun n ↦ by
    simp [pt]
  simp only [Fin.val_last, key]
  refine ⟨fun U hU ↦ ?_, eq_univ_of_forall fun z ↦ ?_⟩
  · obtain ⟨S, ⟨n, rfl⟩, hUS⟩ := hU
    exact (h𝒰 n).1 U ((hcover _ _).1 hUS)
  · have h0 := hex _ (h𝒰 0) x₀
    have hU₀ : U₀ (𝒰 0) = h0.choose := dite_eq_left h0
    by_cases hz : z ∈ U₀ (𝒰 0)
    · refine mem_sUnion.2 ⟨h0.choose, mem_iUnion.2 ⟨0, ?_⟩, hU₀ ▸ hz⟩
      simp [cover, dite_eq_left h0]
    · have hopen : IsOpen (U₀ (𝒰 0)) := hU₀ ▸ (h𝒰 0).1 _ h0.choose_spec.1
      have hfin : (U₀ (𝒰 0))ᶜ.Finite := (isOpen_iff'.1 hopen).resolve_left
        (nonempty_of_mem (hU₀ ▸ h0.choose_spec.2 : x₀ ∈ U₀ (𝒰 0))).ne_empty
      have hc : (U₀ (𝒰 0))ᶜ.Countable ∧ (U₀ (𝒰 0))ᶜ.Nonempty := ⟨hfin.countable, z, hz⟩
      have he : (U₀ (𝒰 0))ᶜ = range (enum (U₀ (𝒰 0))ᶜ) := by
        simp only [enum, dite_eq_left hc]
        exact (hc.1.exists_eq_range hc.2).choose_spec
      obtain ⟨k, hk⟩ : z ∈ range (enum (U₀ (𝒰 0))ᶜ) := he ▸ hz
      have := hcover' _ (h𝒰 (k + 1)) z
      obtain ⟨V, hV, hzV⟩ := mem_sUnion.1 this
      refine mem_sUnion.2 ⟨V, mem_iUnion.2 ⟨k + 1, ?_⟩, hzV⟩
      simpa [← hk] using hV

/-- S000016 has P000182. -/
@[pibase_trait]
theorem hasCountableNetwork : HasCountableNetwork CofiniteReal := by
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis ℝ
  refine ⟨⟨(fun B ↦ WithTopology.ofTopology ⁻¹' B) '' b, fun U hU x hx ↦ ?_, hbc.image _⟩⟩
  have hfin : Uᶜ.Finite := (isOpen_iff'.1 hU).resolve_left (nonempty_of_mem hx).ne_empty
  have hV : IsOpen (WithTopology.toTopology (cofiniteTopology ℝ) ⁻¹' U) := by
    rw [← isClosed_compl_iff, ← preimage_compl]
    exact (hfin.preimage (WithTopology.toTopology_injective _).injOn).isClosed
  obtain ⟨B, hB, hxB, hBV⟩ := hb.exists_subset_of_mem_open (a := x.ofTopology) hx hV
  exact ⟨_, mem_image_of_mem _ hB, hxB, fun y hy ↦ hBV hy⟩

/-- S000016 has P000191 false. -/
@[pibase_trait]
theorem not_hasGDeltaPoints : ¬HasGDeltaPoints CofiniteReal := by
  rintro ⟨h⟩
  set x : CofiniteReal := WithTopology.toTopology _ 0
  obtain ⟨T, hTo, hTc, hT⟩ := h x
  refine not_countable_univ ?_
  have : (univ : Set CofiniteReal) ⊆ {x} ∪ ⋃ t ∈ T, tᶜ := by
    intro y _
    by_cases hy : y = x
    · exact Or.inl hy
    · right
      have : y ∉ ⋂₀ T := hT ▸ hy
      simpa using this
  refine Countable.mono this ((countable_singleton _).union (hTc.biUnion fun t ht ↦ ?_))
  have hx : x ∈ t := (hT ▸ mem_singleton x : x ∈ ⋂₀ T) t ht
  exact ((isOpen_iff'.1 (hTo t ht)).resolve_left (nonempty_of_mem hx).ne_empty).countable

/-- S000016 has P000199. -/
@[pibase_trait]
theorem contractibleSpace : ContractibleSpace CofiniteReal := by
  rw [contractible_iff_id_nullhomotopic]
  let c : CofiniteReal := WithTopology.toTopology _ 1
  classical
  let H : unitInterval × CofiniteReal → CofiniteReal := fun p ↦
    if p.1 = 0 then p.2 else WithTopology.toTopology _ (p.1 : ℝ)
  have hH : Continuous H := by
    refine continuous_of_isClosed_fiber fun z ↦ ?_
    have : H ⁻¹' {z} = ({0} ×ˢ {z}) ∪
        ({p | (p.1 : ℝ) = z.ofTopology} ∩ {_p | z.ofTopology ≠ 0}) := by
      ext ⟨t, x⟩
      by_cases ht : t = 0
      · subst ht
        simp only [H]
        simp only [mem_preimage, mem_singleton_iff, mem_union, mem_prod, true_and]
        refine ⟨Or.inl, ?_⟩
        rintro (h | ⟨h1, h2⟩)
        · exact h
        · exact absurd h1.symm h2
      · have : (t : ℝ) ≠ 0 := fun h ↦ ht (Subtype.ext h)
        simp only [H, mem_preimage, mem_singleton_iff, mem_union, mem_prod, ht,
          false_and, false_or, mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro rfl; exact ⟨rfl, this⟩
        · rintro ⟨h, -⟩; simp [h]
    rw [this]
    exact (isClosed_singleton.prod isClosed_singleton).union
      ((isClosed_eq (continuous_subtypeVal.comp continuous_fst) continuous_const).inter
        isClosed_const)
  exact ⟨c, ⟨⟨⟨H, hH⟩, fun x ↦ by simp [H], fun x ↦ by simp [H, c]⟩⟩⟩

/-- S000016 has P000206. -/
@[pibase_trait]
theorem stronglyChoquetSpace : StronglyChoquetSpace CofiniteReal := by
  refine ⟨⟨fun n h ↦ (h (Fin.last n)).2, fun n h ho hm ↦ ⟨ho, hm, subset_rfl⟩,
    fun m hm _ ↦ ?_⟩⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty, ← compl_univ_iff, compl_iInter] at hne
  refine not_countable_univ (hne ▸ countable_iUnion fun n ↦ ?_)
  exact ((isOpen_iff'.1 (hm n).1).resolve_left (nonempty_of_mem (hm n).2).ne_empty).countable

/-- S000016 has P000222. -/
@[pibase_trait]
theorem hasCofiniteTopology : HasCofiniteTopology CofiniteReal := by
  refine ⟨TopologicalSpace.ext (funext fun s ↦ propext ?_)⟩
  rw [isOpen_iff']
  show _ ↔ (s.Nonempty → sᶜ.Finite)
  rw [← not_nonempty_iff_eq_empty, or_iff_not_imp_left, not_not]

end PiBase.CofiniteReal
