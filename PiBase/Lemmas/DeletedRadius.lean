module

public import Mathlib
public import PiBase.Spaces.DeletedRadius

/-!
# Auxiliary API for the deleted radius topology (S000069)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.DeletedRadius

/-- The topology defining `DeletedRadius`. -/
abbrev tt : TopologicalSpace (ℝ × ℝ) := generateFrom
  {S | ∃ (a b ρ : ℝ), 0 < ρ ∧
      S = {p : (ℝ × ℝ) | (p.1 - a) ^ 2 + (p.2 - b) ^ 2 < ρ ^ 2 ∧
        ¬ (p.2 = b ∧ a < p.1)}}

/-- The underlying point of `DeletedRadius`. -/
abbrev ofT : DeletedRadius → ℝ × ℝ := WithTopology.ofTopology

/-- The point of `DeletedRadius` with given coordinates. -/
abbrev toT : ℝ × ℝ → DeletedRadius := WithTopology.toTopology tt

/-- The basic neighbourhood: the open disc around `p` of radius `ε` without its right radius. -/
def disc (p : ℝ × ℝ) (ε : ℝ) : Set (ℝ × ℝ) :=
  {q | (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 < ε ^ 2 ∧ ¬ (q.2 = p.2 ∧ p.1 < q.1)}

/-- The open Euclidean disc. -/
def ball (p : ℝ × ℝ) (ε : ℝ) : Set (ℝ × ℝ) :=
  {q | (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 < ε ^ 2}

lemma isOpen_ofT_preimage_iff {S : Set (ℝ × ℝ)} : IsOpen (ofT ⁻¹' S) ↔ IsOpen[tt] S := Iff.rfl

lemma isOpen_disc {p : ℝ × ℝ} {ε : ℝ} (hε : 0 < ε) : IsOpen[tt] (disc p ε) :=
  .basic _ ⟨p.1, p.2, ε, hε, rfl⟩

lemma mem_disc_self {p : ℝ × ℝ} {ε : ℝ} (hε : 0 < ε) : p ∈ disc p ε := by
  simp [disc, hε]

lemma disc_mono {p : ℝ × ℝ} {ε δ : ℝ} (h0 : 0 ≤ ε) (h : ε ≤ δ) : disc p ε ⊆ disc p δ := by
  rintro q ⟨h1, h2⟩
  exact ⟨h1.trans_le (by gcongr), h2⟩

lemma isOpen_ball (p : ℝ × ℝ) (ε : ℝ) : IsOpen (ball p ε) :=
  isOpen_lt (by fun_prop) continuous_const

lemma disc_subset_ball (p : ℝ × ℝ) (ε : ℝ) : disc p ε ⊆ ball p ε := fun _ h ↦ h.1

lemma dist_lt_of_mem_disc {p : ℝ × ℝ} {ε : ℝ} (hε : 0 < ε) {q : ℝ × ℝ} (h : q ∈ disc p ε) :
    dist q p < ε := by
  have h1 := h.1
  rw [Prod.dist_eq, max_lt_iff]
  have h2 : (q.1 - p.1) ^ 2 < ε ^ 2 := by nlinarith [sq_nonneg (q.2 - p.2)]
  have h3 : (q.2 - p.2) ^ 2 < ε ^ 2 := by nlinarith [sq_nonneg (q.1 - p.1)]
  rw [Real.dist_eq, Real.dist_eq]
  exact ⟨abs_lt_of_sq_lt_sq h2 hε.le, abs_lt_of_sq_lt_sq h3 hε.le⟩

/-- Every basic neighbourhood of a point contains a smaller basic neighbourhood centered at any
of its points. -/
lemma exists_disc_subset {p q : ℝ × ℝ} {ρ : ℝ} (h : p ∈ disc q ρ) :
    ∃ ε > 0, disc p ε ⊆ disc q ρ := by
  obtain ⟨ε1, hε1, hsub⟩ := Metric.isOpen_iff.1 (isOpen_ball q ρ) p h.1
  by_cases hy : p.2 = q.2
  · refine ⟨ε1, hε1, fun r hr ↦ ⟨hsub (Metric.mem_ball.2 (dist_lt_of_mem_disc hε1 hr)), ?_⟩⟩
    rintro ⟨h1, h2⟩
    have hx : p.1 ≤ q.1 := by
      by_contra hc
      exact h.2 ⟨hy, not_le.1 hc⟩
    exact hr.2 ⟨h1.trans hy.symm, by linarith⟩
  · have hpos : 0 < |p.2 - q.2| := abs_pos.2 (sub_ne_zero.2 hy)
    refine ⟨min ε1 |p.2 - q.2|, lt_min hε1 hpos, fun r hr ↦ ?_⟩
    have hr' := dist_lt_of_mem_disc (lt_min hε1 hpos) hr
    refine ⟨hsub (Metric.mem_ball.2 (hr'.trans_le (min_le_left _ _))), ?_⟩
    rintro ⟨h1, -⟩
    have h3 : dist r p < |p.2 - q.2| := hr'.trans_le (min_le_right _ _)
    have h4 : |r.2 - p.2| ≤ dist r p := by
      rw [Prod.dist_eq, ← Real.dist_eq]
      exact le_max_right _ _
    rw [h1, abs_sub_comm] at h4
    exact absurd (h4.trans_lt h3) (lt_irrefl _)

/-- The neighbourhood basis of `tt`. -/
lemma hasBasis_nhds (p : ℝ × ℝ) : (@nhds _ tt p).HasBasis (fun ε : ℝ ↦ 0 < ε) (disc p) := by
  let _ := tt
  rw [nhds_generateFrom]
  have hdir : DirectedOn (id ⁻¹'o (· ≥ ·)) {s | p ∈ s ∧ s ∈ {S | ∃ (a b ρ : ℝ), 0 < ρ ∧
      S = {p : (ℝ × ℝ) | (p.1 - a) ^ 2 + (p.2 - b) ^ 2 < ρ ^ 2 ∧
        ¬ (p.2 = b ∧ a < p.1)}}} := by
    rintro x ⟨hxp, a, b, ρ, hρ, rfl⟩ y ⟨hyp, a', b', ρ', hρ', rfl⟩
    obtain ⟨ε1, h1, hs1⟩ := exists_disc_subset (p := p) (q := (a, b)) (ρ := ρ) hxp
    obtain ⟨ε2, h2, hs2⟩ := exists_disc_subset (p := p) (q := (a', b')) (ρ := ρ') hyp
    refine ⟨disc p (min ε1 ε2), ⟨mem_disc_self (lt_min h1 h2), p.1, p.2, _, lt_min h1 h2, rfl⟩,
      ?_, ?_⟩
    · exact (disc_mono (lt_min h1 h2).le (min_le_left _ _)).trans hs1
    · exact (disc_mono (lt_min h1 h2).le (min_le_right _ _)).trans hs2
  have hne : {s | p ∈ s ∧ s ∈ {S | ∃ (a b ρ : ℝ), 0 < ρ ∧
      S = {p : (ℝ × ℝ) | (p.1 - a) ^ 2 + (p.2 - b) ^ 2 < ρ ^ 2 ∧
        ¬ (p.2 = b ∧ a < p.1)}}}.Nonempty :=
    ⟨disc p 1, mem_disc_self one_pos, p.1, p.2, 1, one_pos, rfl⟩
  refine (Filter.hasBasis_biInf_principal hdir hne).to_hasBasis ?_ ?_
  · rintro s ⟨hps, a, b, ρ, hρ, rfl⟩
    obtain ⟨ε, hε, hs⟩ := exists_disc_subset (p := p) (q := (a, b)) (ρ := ρ) hps
    exact ⟨ε, hε, hs⟩
  · intro ε hε
    exact ⟨disc p ε, ⟨mem_disc_self hε, p.1, p.2, ε, hε, rfl⟩, subset_rfl⟩

/-- `DeletedRadius` is homeomorphic to the plane with topology `tt`. -/
def hom : @Homeomorph (ℝ × ℝ) DeletedRadius tt _ :=
  @Homeomorph.mk _ _ tt _ ((WithTopology.equiv _ tt).symm) (WithTopology.continuous_toTopology tt)
    (WithTopology.continuous_ofTopology tt)

lemma nhds_toT (p : ℝ × ℝ) : 𝓝 (toT p) = (@nhds _ tt p).map toT :=
  (@Homeomorph.map_nhds_eq _ _ tt _ hom p).symm

lemma mem_nhds_toT_iff {p : ℝ × ℝ} {U : Set DeletedRadius} :
    U ∈ 𝓝 (toT p) ↔ ∃ ε > 0, ∀ q ∈ disc p ε, toT q ∈ U := by
  rw [nhds_toT, (hasBasis_nhds p).map toT |>.mem_iff]
  simp only [image_subset_iff]
  rfl

lemma mem_nhds_iff {x : DeletedRadius} {U : Set DeletedRadius} :
    U ∈ 𝓝 x ↔ ∃ ε > 0, ∀ q ∈ disc (ofT x) ε, toT q ∈ U :=
  mem_nhds_toT_iff (p := ofT x)

/-- Euclidean open sets are open in `tt`. -/
lemma isOpen_tt_of_isOpen {U : Set (ℝ × ℝ)} (hU : IsOpen U) : IsOpen[tt] U := by
  rw [@isOpen_iff_mem_nhds _ tt]
  intro p hp
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU p hp
  refine (hasBasis_nhds p).mem_iff.2 ⟨ε, hε, fun q hq ↦ hsub ?_⟩
  exact Metric.mem_ball.2 (dist_lt_of_mem_disc hε hq)

/-- The identity map from the deleted radius topology to the plane is continuous. -/
lemma continuous_ofT : Continuous ofT := continuous_def.2 fun _ hU ↦ isOpen_tt_of_isOpen hU

lemma preimage_add_disc (v p : ℝ × ℝ) (ε : ℝ) :
    (fun q : ℝ × ℝ ↦ q + v) ⁻¹' disc p ε = disc (p - v) ε := by
  ext q
  simp only [disc, mem_preimage, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨by convert h1 using 2 <;> ring, fun h ↦ h2 ?_⟩ <;>
    obtain ⟨h3, h4⟩ := h <;> constructor <;> linarith

/-- Translations are continuous for `tt`. -/
lemma continuous_add_right (v : ℝ × ℝ) : Continuous[tt, tt] (fun q : ℝ × ℝ ↦ q + v) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro s ⟨a, b, ρ, hρ, rfl⟩
  have := preimage_add_disc v (a, b) ρ
  simp only [disc] at this
  rw [this]
  exact isOpen_disc hρ

/-- Translation by `v` as a self-homeomorphism of `DeletedRadius`. -/
def translate (v : ℝ × ℝ) : DeletedRadius ≃ₜ DeletedRadius where
  toFun x := toT (ofT x + v)
  invFun x := toT (ofT x - v)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by
    let _ : TopologicalSpace (ℝ × ℝ) := tt
    exact (WithTopology.continuous_toTopology tt).comp
      ((continuous_add_right v).comp (WithTopology.continuous_ofTopology tt))
  continuous_invFun := by
    let _ : TopologicalSpace (ℝ × ℝ) := tt
    have := continuous_add_right (-v)
    simp only [← sub_eq_add_neg] at this
    exact (WithTopology.continuous_toTopology tt).comp
      (this.comp (WithTopology.continuous_ofTopology tt))

lemma hasBasis_nhds_toT (p : ℝ × ℝ) :
    (𝓝 (toT p)).HasBasis (fun ε : ℝ ↦ 0 < ε) (fun ε ↦ toT '' disc p ε) := by
  rw [nhds_toT]
  exact (hasBasis_nhds p).map toT

lemma hasBasis_nhds_nat (x : DeletedRadius) :
    (𝓝 x).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ toT '' disc (ofT x) (1 / (n + 1))) := by
  have h := hasBasis_nhds_toT (ofT x)
  have e : x = toT (ofT x) := rfl
  rw [← e] at h
  refine h.to_hasBasis (fun ε hε ↦ ?_) (fun n _ ↦ ⟨1 / (n + 1), by positivity, subset_rfl⟩)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact ⟨n, trivial, image_mono (disc_mono (by positivity) hn.le)⟩

/-- The Euclidean topology, transported to `DeletedRadius`. -/
@[instance_reducible] def eucTop : TopologicalSpace DeletedRadius := induced ofT inferInstance

lemma isEmbedding_ofT : @Topology.IsEmbedding DeletedRadius (ℝ × ℝ) eucTop _ ofT :=
  @Topology.IsEmbedding.induced _ _ ofT _ (WithTopology.ofTopology_injective _)

/-- The (strict) right radius `{(x, p.2) | x > p.1}`. -/
def rad (p : ℝ × ℝ) : Set (ℝ × ℝ) := {q | q.2 = p.2 ∧ p.1 < q.1}

/-- Points `p` in the Euclidean closure of `A` such that, near `p`, the set `A` is contained in
`{p} ∪ rad p`. -/
def Iso (A : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | p ∈ closure A ∧ ∃ ε > 0, A ∩ ball p ε ⊆ insert p (rad p)}

lemma mem_rad_of_mem_closure {A : Set (ℝ × ℝ)} {p q : ℝ × ℝ} {ε : ℝ} (hq : q ∈ closure A)
    (hqp : q ≠ p) (hqb : q ∈ ball p ε) (hA : A ∩ ball p ε ⊆ insert p (rad p)) : q ∈ rad p := by
  have hK : IsClosed {x : ℝ × ℝ | x.2 = p.2 ∧ p.1 ≤ x.1} :=
    (isClosed_eq continuous_snd continuous_const).inter
      (isClosed_le continuous_const continuous_fst)
  have h1 : q ∈ closure (ball p ε ∩ A) := (isOpen_ball p ε).inter_closure ⟨hqb, hq⟩
  have h2 : ball p ε ∩ A ⊆ {x : ℝ × ℝ | x.2 = p.2 ∧ p.1 ≤ x.1} := by
    rintro x ⟨hx1, hx2⟩
    rcases hA ⟨hx2, hx1⟩ with rfl | h
    · exact ⟨rfl, le_rfl⟩
    · exact ⟨h.1, h.2.le⟩
  have h3 := closure_minimal h2 hK h1
  refine ⟨h3.1, lt_of_le_of_ne h3.2 fun h ↦ hqp ?_⟩
  exact Prod.ext h.symm h3.1

/-- The left half disc of radius `ε / 2`. -/
def leftHalf (p : ℝ × ℝ) (ε : ℝ) : Set (ℝ × ℝ) :=
  {y | (y.1 - p.1) ^ 2 + (y.2 - p.2) ^ 2 < (ε / 2) ^ 2 ∧ y.1 < p.1}

lemma isOpen_leftHalf (p : ℝ × ℝ) (ε : ℝ) : IsOpen (leftHalf p ε) := by
  have h1 : IsOpen {y : ℝ × ℝ | (y.1 - p.1) ^ 2 + (y.2 - p.2) ^ 2 < (ε / 2) ^ 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {y : ℝ × ℝ | y.1 < p.1} := isOpen_lt continuous_fst continuous_const
  exact h1.inter h2

lemma leftHalf_nonempty (p : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) : (leftHalf p ε).Nonempty :=
  ⟨(p.1 - ε / 4, p.2), by simp; nlinarith, by simp; linarith⟩

/-- A set of points `p` of the closure of `A` such that `A` near `p` lies in `{p} ∪ rad p` is
countable. -/
lemma countable_iso (A : Set (ℝ × ℝ)) : (Iso A).Countable := by
  classical
  let ε : ℝ × ℝ → ℝ := fun p ↦ if h : p ∈ Iso A then h.2.choose else 1
  have hε : ∀ p ∈ Iso A, 0 < ε p ∧ A ∩ ball p (ε p) ⊆ insert p (rad p) := by
    intro p hp
    simp only [ε, hp, dite_true]
    exact hp.2.choose_spec
  have key : ∀ p ∈ Iso A, ∀ q ∈ Iso A, p ≠ q → ε q ≤ ε p →
      Disjoint (leftHalf p (ε p)) (leftHalf q (ε q)) := by
    intro p hp q hq hpq hle
    rw [Set.disjoint_left]
    intro y hyp hyq
    obtain ⟨hp0, hpA⟩ := hε p hp
    obtain ⟨hq0, hqA⟩ := hε q hq
    have hqb : q ∈ ball p (ε p) := by
      have h1 := hyp.1
      have h2 := hyq.1
      have e1 : (ε q / 2) ^ 2 ≤ (ε p / 2) ^ 2 := by gcongr
      show (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 < ε p ^ 2
      nlinarith [sq_nonneg (q.1 - y.1 - (y.1 - p.1)), sq_nonneg (q.2 - y.2 - (y.2 - p.2))]
    have hqr : q ∈ rad p := mem_rad_of_mem_closure hq.1 hpq.symm hqb hpA
    have hpb : p ∈ ball q (ε q) := by
      obtain ⟨h1, h2⟩ := hqr
      have h3 := hyq.1
      have h4 := hyp.2
      have h5 := hyq.2
      show (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 < ε q ^ 2
      rw [h1]
      nlinarith [sq_nonneg (y.2 - q.2)]
    have hpr : p ∈ rad q := mem_rad_of_mem_closure hp.1 hpq hpb hqA
    exact absurd hqr.2 (not_lt.2 hpr.2.le)
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun p ↦ leftHalf p (ε p)) ?_
    (fun p _ ↦ isOpen_leftHalf _ _) (fun p hp ↦ leftHalf_nonempty p (hε p hp).1)
  intro p hp q hq hpq
  rcases le_total (ε q) (ε p) with h | h
  · exact key p hp q hq hpq h
  · exact (key q hq p hp hpq.symm h).symm

lemma isClosed_singleton_ofT (c : ℝ × ℝ) : IsClosed (ofT ⁻¹' {c}) :=
  isClosed_singleton.preimage continuous_ofT

/-- Closed sets of `DeletedRadius` are `G_δ`. -/
lemma isGδ_of_isClosed {F : Set DeletedRadius} (hF : IsClosed F) : IsGδ F := by
  set A : Set (ℝ × ℝ) := ofT '' F with hA
  have hC : (Iso A \ A).Countable := (countable_iso A).mono sdiff_subset
  have hsub : closure A \ A ⊆ Iso A \ A := by
    rintro p ⟨hpc, hpA⟩
    refine ⟨⟨hpc, ?_⟩, hpA⟩
    have hopen : IsOpen Fᶜ := hF.isOpen_compl
    have hp : toT p ∈ Fᶜ := fun h ↦ hpA ⟨_, h, rfl⟩
    obtain ⟨ε, hε, hεU⟩ := mem_nhds_toT_iff.1 (hopen.mem_nhds hp)
    refine ⟨ε, hε, ?_⟩
    rintro q ⟨hqA, hqb⟩
    by_cases hqd : q ∈ disc p ε
    · exact absurd hqA (fun h ↦ by
        obtain ⟨x, hxF, hxq⟩ := h
        exact hεU q hqd (hxq ▸ hxF))
    · right
      have : ¬ ¬ (q.2 = p.2 ∧ p.1 < q.1) := fun h ↦ hqd ⟨hqb, h⟩
      exact not_not.1 this
  have heq : F = ofT ⁻¹' closure A ∩ ⋂ c ∈ Iso A \ A, (ofT ⁻¹' {c})ᶜ := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_iInter, mem_compl_iff, mem_singleton_iff]
    constructor
    · intro hx
      refine ⟨subset_closure ⟨x, hx, rfl⟩, fun c hc hxc ↦ hc.2 ?_⟩
      exact hxc ▸ ⟨x, hx, rfl⟩
    · rintro ⟨h1, h2⟩
      by_contra hx
      have hxA : ofT x ∉ A := by
        rintro ⟨y, hy, hyx⟩
        exact hx (WithTopology.ofTopology_injective _ hyx ▸ hy)
      exact h2 (ofT x) (hsub ⟨h1, hxA⟩) rfl
  rw [heq]
  refine IsGδ.inter (IsClosed.isGδ isClosed_closure |>.preimage continuous_ofT) ?_
  exact IsGδ.biInter hC fun c _ ↦ (isClosed_singleton_ofT c).isOpen_compl.isGδ

/-- Every subset of `DeletedRadius` has a countable subset with it in the closure. -/
lemma exists_countable_subset_closure (S : Set DeletedRadius) :
    ∃ c ⊆ S, c.Countable ∧ S ⊆ closure c := by
  set A : Set (ℝ × ℝ) := ofT '' S with hA
  obtain ⟨D0, hD0A, hD0c, hAD0⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace A).exists_countable_dense_subset
  have hinj : Function.Injective (ofT : DeletedRadius → ℝ × ℝ) :=
    WithTopology.ofTopology_injective _
  set c0 : Set DeletedRadius := {x | x ∈ S ∧ ofT x ∈ D0} with hc0
  have hc0c : c0.Countable := (hD0c.preimage hinj).mono fun x hx ↦ hx.2
  set Bad : Set DeletedRadius := S \ closure c0 with hBad
  have hBadc : Bad.Countable := by
    refine (countable_iso A).preimage_of_injOn (hinj.injOn) |>.mono ?_
    rintro x ⟨hxS, hxc⟩
    have hxA : ofT x ∈ A := ⟨x, hxS, rfl⟩
    refine ⟨subset_closure hxA, ?_⟩
    obtain ⟨ε, hε, hεU⟩ := mem_nhds_iff.1 (isClosed_closure.isOpen_compl.mem_nhds hxc) |>.imp
      fun _ h ↦ h
    refine ⟨ε, hε, ?_⟩
    rintro z ⟨hzA, hzb⟩
    by_contra hz
    have hK : IsClosed {q : ℝ × ℝ | q.2 = (ofT x).2 ∧ (ofT x).1 ≤ q.1} :=
      (isClosed_eq continuous_snd continuous_const).inter
        (isClosed_le continuous_const continuous_fst)
    have hzK : z ∉ {q : ℝ × ℝ | q.2 = (ofT x).2 ∧ (ofT x).1 ≤ q.1} := by
      rintro ⟨h1, h2⟩
      apply hz
      rcases h2.eq_or_lt with h2 | h2
      · left; exact Prod.ext h2.symm h1
      · right; exact ⟨h1, h2⟩
    have hW : IsOpen (ball (ofT x) ε ∩ {q : ℝ × ℝ | q.2 = (ofT x).2 ∧ (ofT x).1 ≤ q.1}ᶜ) :=
      (isOpen_ball _ _).inter hK.isOpen_compl
    obtain ⟨q, ⟨hqb, hqK⟩, hqD0⟩ := mem_closure_iff.1 (hAD0 hzA) _ hW ⟨hzb, hzK⟩
    have hqdisc : q ∈ disc (ofT x) ε := ⟨hqb, fun h ↦ hqK ⟨h.1, h.2.le⟩⟩
    have := hεU q hqdisc
    refine this (subset_closure ⟨?_, ?_⟩)
    · obtain ⟨y, hyS, hyq⟩ := hD0A hqD0
      exact (by simpa [toT] using hyq ▸ hyS : toT q ∈ S)
    · exact hqD0
  refine ⟨c0 ∪ Bad, ?_, hc0c.union hBadc, ?_⟩
  · exact union_subset (fun x hx ↦ hx.1) sdiff_subset
  · intro x hx
    by_cases hxc : x ∈ closure c0
    · exact closure_mono subset_union_left hxc
    · exact subset_closure (Or.inr ⟨hx, hxc⟩)

/-- The `tt`-closure of `disc p ε` contains the whole Euclidean disc. -/
lemma toT_mem_closure_disc {p y : ℝ × ℝ} {ε : ℝ} (hy : y ∈ ball p ε) :
    toT y ∈ closure (ofT ⁻¹' disc p ε) := by
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨δ, hδ, hδU⟩ := mem_nhds_toT_iff.1 hU
  obtain ⟨ε1, hε1, hsub⟩ := Metric.isOpen_iff.1 (isOpen_ball p ε) y hy
  have hex : ∀ m c : ℝ, 0 < m → ∃ η, (0 < η ∧ η < m) ∧ η ≠ c := by
    intro m c hm
    by_cases h : m / 2 = c
    · exact ⟨m / 3, ⟨by positivity, by linarith⟩, by intro h'; linarith⟩
    · exact ⟨m / 2, ⟨by positivity, by linarith⟩, h⟩
  obtain ⟨η, ⟨hη0, hη1⟩, hηne⟩ := hex (min δ ε1) (p.2 - y.2) (lt_min hδ hε1)
  have hη2 : η < δ := hη1.trans_le (min_le_left _ _)
  have hη3 : η < ε1 := hη1.trans_le (min_le_right _ _)
  refine ⟨toT (y.1, y.2 + η), hδU _ ⟨?_, ?_⟩, ?_⟩
  · simp only
    rw [sub_self]
    have : (y.2 + η - y.2) ^ 2 < δ ^ 2 := by
      rw [add_sub_cancel_left]; exact pow_lt_pow_left₀ hη2 hη0.le two_ne_zero
    simpa using this
  · simp
  · refine ⟨hsub (Metric.mem_ball.2 ?_), ?_⟩
    · rw [Prod.dist_eq]
      simp [abs_of_pos hη0, hη3, hε1]
    · rintro ⟨h1, -⟩
      exact hηne (by simp at h1; linarith)

/-- A subspace of `DeletedRadius` containing a Euclidean disc is not regular. -/
lemma not_regularSpace_of_ball_subset (U : Set DeletedRadius) (p : ℝ × ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hU : ofT ⁻¹' ball p ρ ⊆ U) : ¬ RegularSpace U := by
  intro hreg
  have hpU : toT p ∈ U := hU (by show (p.1 - p.1) ^ 2 + (p.2 - p.2) ^ 2 < ρ ^ 2; simp [hρ])
  set a : U := ⟨toT p, hpU⟩ with ha
  have hW : {z : U | ofT z.1 ∈ disc p ρ} ∈ 𝓝 a := by
    have : IsOpen (Subtype.val ⁻¹' (ofT ⁻¹' disc p ρ) : Set U) :=
      ((isOpen_ofT_preimage_iff.2 (isOpen_disc hρ)).preimage continuous_subtypeVal)
    exact this.mem_nhds (mem_disc_self hρ)
  obtain ⟨V, hVn, hVc, hVW⟩ := exists_mem_nhds_isClosed_subset hW
  obtain ⟨u, hu, huV⟩ := (mem_nhds_subtype U a V).1 hVn
  obtain ⟨δ, hδ, hδu⟩ := mem_nhds_toT_iff.1 hu
  set δ' := min δ ρ with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ hρ
  have hdisc : ofT ⁻¹' disc p δ' ⊆ U := fun x hx ↦
    hU (disc_subset_ball _ _ (disc_mono hδ'0.le (min_le_right _ _) hx))
  set y : ℝ × ℝ := (p.1 + δ' / 2, p.2) with hy
  have hyb : y ∈ ball p δ' := by
    show (p.1 + δ' / 2 - p.1) ^ 2 + (p.2 - p.2) ^ 2 < δ' ^ 2
    nlinarith
  have hyU : toT y ∈ U := hU (by
    show (p.1 + δ' / 2 - p.1) ^ 2 + (p.2 - p.2) ^ 2 < ρ ^ 2
    have : δ' ≤ ρ := min_le_right _ _
    nlinarith)
  have hcl : (⟨toT y, hyU⟩ : U) ∈ closure {z : U | ofT z.1 ∈ disc p δ'} := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    refine closure_mono ?_ (toT_mem_closure_disc hyb)
    intro x hx
    exact ⟨⟨x, hdisc hx⟩, hx, rfl⟩
  have hsub : {z : U | ofT z.1 ∈ disc p δ'} ⊆ V := by
    intro z hz
    apply huV
    exact hδu _ (disc_mono hδ'0.le (min_le_left _ _) hz)
  have := hVW (hVc.closure_subset_iff.2 hsub hcl)
  exact this.2 ⟨rfl, by show p.1 < p.1 + δ' / 2; linarith⟩

/-- An uncountable set of reals has a point that is a limit from the left of the set. -/
lemma exists_left_limit {A : Set ℝ} (hA : ¬ A.Countable) :
    ∃ x ∈ A, ∀ δ > 0, ∃ y ∈ A, x - δ < y ∧ y < x := by
  by_contra h
  push Not at h
  apply hA
  choose! δ hδ hδA using h
  have hq : ∀ x ∈ A, ∃ q : ℚ, x - δ x < q ∧ (q : ℝ) < x := fun x hx ↦
    exists_rat_btwn (by linarith [hδ x hx])
  choose! q hq1 hq2 using hq
  refine Set.MapsTo.countable_of_injOn (f := q) (t := (univ : Set ℚ)) (fun _ _ ↦ trivial) ?_
    countable_univ
  intro x hx x' hx' hxx
  have hxx' : (q x : ℝ) = q x' := by rw [hxx]
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hδA x' hx' x hx (by linarith [hq1 x' hx', hq2 x hx])
    linarith
  · have := hδA x hx x' hx' (by linarith [hq1 x hx, hq2 x' hx'])
    linarith

/-- The Lindelöf property of the (reflected) Sorgenfrey line: countably many of the intervals
`(a - ε a, a]` cover `ℝ`. -/
lemma exists_countable_cover_Ioc (ε : ℝ → ℝ) (hε : ∀ a, 0 < ε a) :
    ∃ T : Set ℝ, T.Countable ∧ ∀ b, ∃ a ∈ T, a - ε a < b ∧ b ≤ a := by
  obtain ⟨T1, hT1c, hT1⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun a : ℝ ↦ Ioo (a - ε a) a) (fun _ ↦ isOpen_Ioo)
  set O : Set ℝ := ⋃ a, Ioo (a - ε a) a with hO
  have hbad : (Oᶜ).Countable := by
    refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun a ↦ Ioo (a - ε a) a) ?_
      (fun _ _ ↦ isOpen_Ioo) (fun a _ ↦ nonempty_Ioo.2 (by linarith [hε a]))
    have key : ∀ b ∈ Oᶜ, ∀ b' ∈ Oᶜ, b < b' → Disjoint (Ioo (b - ε b) b) (Ioo (b' - ε b') b') := by
      intro b hb b' hb' hlt
      rw [Set.disjoint_left]
      rintro z ⟨hz1, hz2⟩ ⟨hz3, hz4⟩
      exact hb (mem_iUnion.2 ⟨b', by constructor <;> linarith⟩)
    intro b hb b' hb' hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key b hb b' hb' h
    · exact (key b' hb' b hb h).symm
  refine ⟨T1 ∪ Oᶜ, hT1c.union hbad, fun b ↦ ?_⟩
  by_cases hb : b ∈ O
  · rw [← hT1] at hb
    obtain ⟨a, haT, hab⟩ := mem_iUnion₂.1 hb
    exact ⟨a, Or.inl haT, hab.1, hab.2.le⟩
  · exact ⟨b, Or.inr hb, by linarith [hε b], le_rfl⟩

/-- Countable subcover lemma for `DeletedRadius`. -/
lemma exists_countable_subcover {ι : Type} (U : ι → Set DeletedRadius) (hU : ∀ i, IsOpen (U i))
    (hcov : (univ : Set DeletedRadius) ⊆ ⋃ i, U i) :
    ∃ t : Set ι, t.Countable ∧ (univ : Set DeletedRadius) ⊆ ⋃ i ∈ t, U i := by
  have h1 : ∀ p : ℝ × ℝ, ∃ i, ∃ ε > 0, ∀ q ∈ disc p ε, toT q ∈ U i := by
    intro p
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (mem_univ (toT p)))
    obtain ⟨ε, hε, h⟩ := mem_nhds_toT_iff.1 ((hU i).mem_nhds hi)
    exact ⟨i, ε, hε, h⟩
  choose idx eps heps hsub using h1
  have h2 : ∀ y : ℝ, ∃ T : Set ℝ, T.Countable ∧ ∀ b, ∃ a ∈ T, a - eps (a, y) < b ∧ b ≤ a :=
    fun y ↦ exists_countable_cover_Ioc (fun a ↦ eps (a, y)) (fun a ↦ heps _)
  choose T hTc hT using h2
  -- the line `y = const` is covered by `U (idx (a, y))`, `a ∈ T y`
  have hline : ∀ x y : ℝ, ∃ a ∈ T y, toT (x, y) ∈ U (idx (a, y)) := by
    intro x y
    obtain ⟨a, haT, ha1, ha2⟩ := hT y x
    refine ⟨a, haT, hsub (a, y) _ ⟨?_, fun h ↦ by linarith [h.2]⟩⟩
    show (x - a) ^ 2 + (y - y) ^ 2 < eps (a, y) ^ 2
    have := heps (a, y)
    nlinarith
  set V : ℝ → Set (ℝ × ℝ) := fun y ↦ {q | ∃ a ∈ T y, toT q ∈ U (idx (a, y))} with hV
  have hVball : ∀ p : ℝ × ℝ, p ∈ interior (V p.2) := by
    intro p
    obtain ⟨a, haT, hpa⟩ := hline p.1 p.2
    obtain ⟨r, hr, hrsub⟩ := mem_nhds_toT_iff.1 ((hU (idx (a, p.2))).mem_nhds hpa)
    refine mem_interior.2 ⟨ball p r, ?_, isOpen_ball p r, mem_disc_self hr |>.1⟩
    intro q hq
    by_cases hqd : q ∈ disc p r
    · exact ⟨a, haT, hrsub q hqd⟩
    · have hq2 : q.2 = p.2 := by
        by_contra h
        exact hqd ⟨hq, fun h' ↦ h h'.1⟩
      obtain ⟨a', ha', h'⟩ := hline q.1 p.2
      refine ⟨a', ha', ?_⟩
      have hq' : q = (q.1, p.2) := Prod.ext rfl hq2
      rw [hq']
      exact h'
  obtain ⟨T', hT'c, hT'⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun y ↦ interior (V y)) (fun y ↦ isOpen_interior)
  refine ⟨⋃ y ∈ T', (fun a ↦ idx (a, y)) '' T y, ?_, ?_⟩
  · exact hT'c.biUnion fun y _ ↦ (hTc y).image _
  · intro x _
    have hx : ofT x ∈ ⋃ y, interior (V y) := mem_iUnion.2 ⟨(ofT x).2, hVball _⟩
    rw [← hT'] at hx
    obtain ⟨y, hyT', hxy⟩ := mem_iUnion₂.1 hx
    obtain ⟨a, haT, hxa⟩ := interior_subset hxy
    exact mem_iUnion₂.2 ⟨idx (a, y), mem_iUnion₂.2 ⟨y, hyT', mem_image_of_mem _ haT⟩, hxa⟩

/-- A map into `DeletedRadius` which is Euclidean continuous and does not meet the right radius
of the image of nearby points is continuous. -/
lemma continuous_toT_comp {X : Type*} [TopologicalSpace X] {f : X → ℝ × ℝ} (hf : Continuous f)
    (hloc : ∀ t, ∀ᶠ s in 𝓝 t, f s ∉ rad (f t)) : Continuous (fun s ↦ toT (f s)) := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  refine Filter.tendsto_def.2 fun U hU ↦ ?_
  obtain ⟨ε, hε, hεU⟩ := mem_nhds_toT_iff.1 hU
  have hb : ∀ᶠ s in 𝓝 t, f s ∈ ball (f t) ε :=
    hf.continuousAt.eventually ((isOpen_ball _ _).mem_nhds (mem_disc_self hε).1)
  filter_upwards [hb, hloc t] with s hs1 hs2
  exact hεU _ ⟨hs1, fun h ↦ hs2 ⟨h.1, h.2⟩⟩

/-- A path from `a` to `b` in the plane: a segment, or an arc if `a` and `b` are on the same
horizontal line. -/
noncomputable def pathFun (a b : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2) + (if a.2 = b.2 then t * (1 - t) else 0))

lemma continuous_pathFun (a b : ℝ × ℝ) : Continuous (pathFun a b) := by
  unfold pathFun
  split_ifs <;> fun_prop

lemma pathFun_zero (a b : ℝ × ℝ) : pathFun a b 0 = a := by simp [pathFun]

lemma pathFun_one (a b : ℝ × ℝ) : pathFun a b 1 = b := by simp [pathFun]

lemma pathFun_injective {a b : ℝ × ℝ} (hab : a ≠ b) : Function.Injective (pathFun a b) := by
  intro s t hst
  have h1 := congrArg Prod.fst hst
  have h2 := congrArg Prod.snd hst
  simp only [pathFun] at h1 h2
  by_cases h : a.2 = b.2
  · have hne : b.1 - a.1 ≠ 0 := by
      intro h'
      exact hab (Prod.ext (by linarith) h)
    have : (s - t) * (b.1 - a.1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hne
  · simp only [h, ite_false] at h2
    have : (s - t) * (b.2 - a.2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · exact absurd (by linarith) h

lemma eventually_pathFun_not_mem_rad (a b : ℝ × ℝ) (t : ℝ) :
    ∀ᶠ s in 𝓝 t, pathFun a b s ∉ rad (pathFun a b t) := by
  by_cases h : a.2 = b.2
  · by_cases ht : t = 1 / 2
    · refine Filter.Eventually.of_forall fun s hs ↦ ?_
      obtain ⟨h1, h2⟩ := hs
      simp only [pathFun, h, ite_true] at h1 h2
      have : (s - 1 / 2) ^ 2 = 0 := by subst ht; nlinarith
      have hs' : s = 1 / 2 := by nlinarith [sq_nonneg (s - 1 / 2)]
      subst ht hs'
      exact lt_irrefl _ h2
    · filter_upwards [eventually_ne_nhds (a := t) (b := 1 - t) (by intro h'; apply ht; linarith)]
        with s hs hmem
      obtain ⟨h1, h2⟩ := hmem
      simp only [pathFun, h, ite_true] at h1 h2
      have : (s - t) * (1 - s - t) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h' | h'
      · have : s = t := by linarith
        subst this
        exact lt_irrefl _ h2
      · exact hs (by linarith)
  · refine Filter.Eventually.of_forall fun s hs ↦ ?_
    obtain ⟨h1, h2⟩ := hs
    simp only [pathFun, h, ite_false] at h1 h2
    have : (s - t) * (b.2 - a.2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · have : s = t := by linarith
      subst this
      exact lt_irrefl _ h2
    · exact h (by linarith)

/-- A distinct pair of points of `DeletedRadius` is joined by an injective path. -/
lemma exists_injective_path (x y : DeletedRadius) (h : x ≠ y) :
    ∃ γ : Path x y, Function.Injective γ := by
  have hne : ofT x ≠ ofT y := fun h' ↦ h (WithTopology.ofTopology_injective _ h')
  let γ : Path x y :=
    { toFun := fun s ↦ toT (pathFun (ofT x) (ofT y) (s : ℝ))
      continuous_toFun := continuous_toT_comp
        ((continuous_pathFun _ _).comp continuous_subtypeVal) fun t ↦
          (continuous_subtypeVal.tendsto t).eventually
            (eventually_pathFun_not_mem_rad (ofT x) (ofT y) (t : ℝ))
      source' := by simp [pathFun_zero]
      target' := by simp [pathFun_one] }
  refine ⟨γ, fun s t hst ↦ ?_⟩
  have : pathFun (ofT x) (ofT y) (s : ℝ) = pathFun (ofT x) (ofT y) (t : ℝ) := congrArg ofT hst
  exact Subtype.ext (pathFun_injective hne this)

/-- If `u` contains `disc q ε` (outside the point `p`), then it contains `ball q ε` (outside `p`),
provided `u` and `v` split the complement of `p` into `tt`-open pieces. -/
lemma mem_of_mem_ball_of_split (p : ℝ × ℝ) {u v : Set (ℝ × ℝ)} (hv : IsOpen[tt] v)
    (hcov : ∀ w, w ≠ p → w ∈ u ∨ w ∈ v) (hdis : ∀ w, w ≠ p → w ∈ u → w ∈ v → False)
    {q : ℝ × ℝ} {ε : ℝ} (hq : ∀ q' ∈ disc q ε, q' ∈ u) {r : ℝ × ℝ} (hr : r ∈ ball q ε)
    (hrp : r ≠ p) : r ∈ u := by
  by_contra hru
  have hrv : r ∈ v := (hcov r hrp).resolve_left hru
  have hvn : v ∈ @nhds _ tt r := @IsOpen.mem_nhds _ tt _ _ hv hrv
  obtain ⟨δ, hδ, hδv⟩ := (hasBasis_nhds r).mem_iff.1 hvn
  obtain ⟨ε1, hε1, hsub⟩ := Metric.isOpen_iff.1 (isOpen_ball q ε) r hr
  have hm : 0 < min δ ε1 := lt_min hδ hε1
  obtain ⟨η, ⟨⟨hη0, hη1⟩, hη2⟩⟩ := ((Set.Ioo_infinite hm).sdiff
    (Set.toFinite {q.2 - r.2, p.2 - r.2})).nonempty
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hη2
  have hηδ : η < δ := hη1.trans_le (min_le_left _ _)
  have hηε : η < ε1 := hη1.trans_le (min_le_right _ _)
  set z : ℝ × ℝ := (r.1, r.2 + η) with hz
  have hzr : z ∈ disc r δ := by
    refine ⟨?_, fun h ↦ by simp [hz] at h⟩
    show (r.1 - r.1) ^ 2 + (r.2 + η - r.2) ^ 2 < δ ^ 2
    nlinarith
  have hzq : z ∈ disc q ε := by
    refine ⟨hsub (Metric.mem_ball.2 ?_), fun h ↦ hη2.1 (by simp [hz] at h; linarith [h.1])⟩
    rw [Prod.dist_eq]
    simp [hz, abs_of_pos hη0, hηε, hε1]
  have hzp : z ≠ p := fun h ↦ hη2.2 (by rw [← h]; simp [hz])
  exact hdis z hzp (hq z hzq) (hδv hzr)

lemma rank_prod_real_gt_one : 1 < Module.rank ℝ (ℝ × ℝ) := by
  simp [rank_prod]
  rw [one_add_one_eq_two]
  exact Cardinal.one_lt_two

/-- The Euclidean-open set formed from the basic discs inside `u` centered at points other
than `p`. -/
def bigUnion (p : ℝ × ℝ) (u : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  ⋃ (q : ℝ × ℝ) (_ : q ∈ u ∧ q ≠ p) (ε : ℝ) (_ : 0 < ε ∧ ∀ q' ∈ disc q ε, q' ∈ u), ball q ε

lemma isOpen_bigUnion (p : ℝ × ℝ) (u : Set (ℝ × ℝ)) : IsOpen (bigUnion p u) :=
  isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
    isOpen_ball _ _

/-- The complement of a point in `DeletedRadius` is preconnected. -/
lemma isPreconnected_compl_singleton (x : DeletedRadius) :
    IsPreconnected ({x}ᶜ : Set DeletedRadius) := by
  intro u v hu hv hcov ⟨a, haS, hau⟩ ⟨b, hbS, hbv⟩
  by_contra hcon
  rw [not_nonempty_iff_eq_empty] at hcon
  set p := ofT x with hp
  have hne : ∀ w : ℝ × ℝ, w ≠ p → toT w ∈ ({x}ᶜ : Set DeletedRadius) := fun w hw h ↦
    hw (congrArg ofT h)
  have hcov' : ∀ w, w ≠ p → w ∈ toT ⁻¹' u ∨ w ∈ toT ⁻¹' v := fun w hw ↦ hcov (hne w hw)
  have hdis' : ∀ w, w ≠ p → w ∈ toT ⁻¹' u → w ∈ toT ⁻¹' v → False := fun w hw h1 h2 ↦ by
    have : toT w ∈ ({x}ᶜ : Set DeletedRadius) ∩ (u ∩ v) := ⟨hne w hw, h1, h2⟩
    rw [hcon] at this
    exact this
  have hu' : IsOpen[tt] (toT ⁻¹' u) := hu
  have hv' : IsOpen[tt] (toT ⁻¹' v) := hv
  have hconn : IsPreconnected ({p}ᶜ : Set (ℝ × ℝ)) :=
    (isConnected_compl_singleton_of_one_lt_rank (rank_prod_real_gt_one) p).isPreconnected
  have key : ∀ (u v : Set (ℝ × ℝ)), IsOpen[tt] u → IsOpen[tt] v → (∀ w, w ≠ p → w ∈ u ∨ w ∈ v) →
      (∀ w, w ≠ p → w ∈ u → w ∈ v → False) → ∀ w, w ≠ p → (w ∈ bigUnion p u ↔ w ∈ u) := by
    intro u v hu hv hcov hdis w hwp
    constructor
    · intro hw
      simp only [bigUnion, mem_iUnion] at hw
      obtain ⟨q, ⟨hqu, hqp⟩, ε, ⟨hε, hq⟩, hwb⟩ := hw
      exact mem_of_mem_ball_of_split p hv hcov hdis hq hwb hwp
    · intro hw
      obtain ⟨ε, hε, hq⟩ := (hasBasis_nhds w).mem_iff.1 (@IsOpen.mem_nhds _ tt _ _ hu hw)
      simp only [bigUnion, mem_iUnion]
      exact ⟨w, ⟨hw, hwp⟩, ε, ⟨hε, hq⟩, by
        show (w.1 - w.1) ^ 2 + (w.2 - w.2) ^ 2 < ε ^ 2
        simp [hε]⟩
  have k1 := key _ _ hu' hv' hcov' hdis'
  have k2 := key _ _ hv' hu' (fun w hw ↦ (hcov' w hw).symm)
    (fun w hw h1 h2 ↦ hdis' w hw h2 h1)
  have hap : ofT a ≠ p := fun h ↦ haS (by simpa using congrArg toT h)
  have hbp : ofT b ≠ p := fun h ↦ hbS (by simpa using congrArg toT h)
  obtain ⟨w, hwp, hw1, hw2⟩ := hconn (bigUnion p (toT ⁻¹' u)) (bigUnion p (toT ⁻¹' v))
    (isOpen_bigUnion _ _) (isOpen_bigUnion _ _)
    (fun w hw ↦ (hcov' w hw).elim (fun h ↦ Or.inl ((k1 w hw).2 h))
      (fun h ↦ Or.inr ((k2 w hw).2 h)))
    ⟨ofT a, hap, (k1 _ hap).2 hau⟩ ⟨ofT b, hbp, (k2 _ hbp).2 hbv⟩
  exact hdis' w hwp ((k1 w hwp).1 hw1) ((k2 w hwp).1 hw2)

end PiBase.DeletedRadius
