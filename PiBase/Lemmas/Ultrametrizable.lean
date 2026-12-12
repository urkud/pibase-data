module

public import Mathlib
public import PiBase.Properties.Common
public import PiBase.Properties.UltraparacompactSpace
public import PiBase.Properties.UltrametrizableSpace

/-!
# Metrizable ultraparacompact spaces are ultrametrizable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Metric

namespace PiBase

section

open scoped Classical

variable {X : Type*}

/-- An open partition of `X`. -/
def IsOpenPartition [TopologicalSpace X] (𝒬 : Set (Set X)) : Prop :=
  IsOpenSetCover 𝒬 ∧ 𝒬.PairwiseDisjoint id

variable [MetricSpace X]

lemma exists_partition_refinement_fine [UltraparacompactSpace X] {𝒬 : Set (Set X)}
    (h𝒬 : IsOpenPartition 𝒬) (r : ℝ) (hr : 0 < r) :
    ∃ 𝒱, IsOpenPartition 𝒱 ∧ (∀ V ∈ 𝒱, ∃ U ∈ 𝒬, V ⊆ U) ∧ ∀ V ∈ 𝒱, ∃ c, V ⊆ ball c r := by
  obtain ⟨𝒱, h𝒱, href, hd⟩ := UltraparacompactSpace.exists_refinement
    {W | ∃ U ∈ 𝒬, ∃ c, W = U ∩ ball c r}
    ⟨by rintro _ ⟨U, hU, c, rfl⟩; exact (h𝒬.1.1 U hU).inter isOpen_ball, by
      rw [eq_univ_iff_forall]; intro x
      have : x ∈ ⋃₀ 𝒬 := by rw [h𝒬.1.2]; trivial
      obtain ⟨U, hU, hxU⟩ := this
      exact ⟨_, ⟨U, hU, x, rfl⟩, hxU, mem_ball_self hr⟩⟩
  refine ⟨𝒱, ⟨h𝒱, hd⟩, fun V hV => ?_, fun V hV => ?_⟩
  · obtain ⟨_, ⟨U, hU, c, rfl⟩, hVU⟩ := href V hV
    exact ⟨U, hU, hVU.trans inter_subset_left⟩
  · obtain ⟨_, ⟨U, hU, c, rfl⟩, hVU⟩ := href V hV
    exact ⟨c, hVU.trans inter_subset_right⟩

lemma exists_partition_seq [UltraparacompactSpace X] :
    ∃ P : ℕ → Set (Set X), (∀ n, IsOpenPartition (P n)) ∧ P 0 = {univ} ∧
      (∀ n, ∀ V ∈ P (n + 1), ∃ U ∈ P n, V ⊆ U) ∧
      ∀ n, ∀ V ∈ P (n + 1), ∃ c, V ⊆ ball c (1 / (n + 1 : ℝ)) := by
  have step : ∀ (𝒬 : {𝒬 : Set (Set X) // IsOpenPartition 𝒬}) (n : ℕ),
      ∃ 𝒱 : {𝒬 : Set (Set X) // IsOpenPartition 𝒬}, (∀ V ∈ 𝒱.1, ∃ U ∈ 𝒬.1, V ⊆ U) ∧
        ∀ V ∈ 𝒱.1, ∃ c, V ⊆ ball c (1 / (n + 1 : ℝ)) := by
    intro 𝒬 n
    obtain ⟨𝒱, h1, h2, h3⟩ := exists_partition_refinement_fine 𝒬.2 (1 / (n + 1 : ℝ))
      (by positivity)
    exact ⟨⟨𝒱, h1⟩, h2, h3⟩
  choose s hs1 hs2 using step
  let init : {𝒬 : Set (Set X) // IsOpenPartition 𝒬} :=
    ⟨{univ}, ⟨⟨by simp, by simp⟩, Set.pairwiseDisjoint_singleton _ _⟩⟩
  let R : ℕ → {𝒬 : Set (Set X) // IsOpenPartition 𝒬} :=
    fun n => Nat.rec init (fun n 𝒬 => s 𝒬 n) n
  exact ⟨fun n => (R n).1, fun n => (R n).2, rfl, fun n => hs1 (R n) n, fun n => hs2 (R n) n⟩

/-- `x` and `y` lie in the same member of `P n`. -/
def PRel (P : ℕ → Set (Set X)) (n : ℕ) (x y : X) : Prop := ∃ V ∈ P n, x ∈ V ∧ y ∈ V

lemma PRel.symm {P : ℕ → Set (Set X)} {n : ℕ} {x y : X} (h : PRel P n x y) : PRel P n y x := by
  obtain ⟨V, hV, hx, hy⟩ := h
  exact ⟨V, hV, hy, hx⟩

section PRel

variable {P : ℕ → Set (Set X)} (hP : ∀ n, IsOpenPartition (P n))

include hP

lemma PRel.refl (n : ℕ) (x : X) : PRel P n x x := by
  have : x ∈ ⋃₀ P n := by rw [(hP n).1.2]; trivial
  obtain ⟨V, hV, hx⟩ := this
  exact ⟨V, hV, hx, hx⟩

lemma PRel.trans {n : ℕ} {x y z : X} (h : PRel P n x y) (h' : PRel P n y z) :
    PRel P n x z := by
  obtain ⟨V, hV, hx, hy⟩ := h
  obtain ⟨W, hW, hy', hz⟩ := h'
  have : V = W := by
    by_contra hne
    exact disjoint_left.1 ((hP n).2 hV hW hne) hy hy'
  subst this
  exact ⟨V, hV, hx, hz⟩

lemma PRel.isOpen (n : ℕ) (x : X) : IsOpen {y | PRel P n x y} := by
  have : {y | PRel P n x y} = ⋃ V ∈ {V ∈ P n | x ∈ V}, V := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨V, hV, hx, hy⟩; exact ⟨V, ⟨hV, hx⟩, hy⟩
    · rintro ⟨V, ⟨hV, hx⟩, hy⟩; exact ⟨V, hV, hx, hy⟩
  rw [this]
  exact isOpen_biUnion fun V hV => (hP n).1.1 V hV.1

lemma PRel.mem_nhds (n : ℕ) (x : X) : {y | PRel P n x y} ∈ 𝓝 x :=
  (PRel.isOpen hP n x).mem_nhds (PRel.refl hP n x)

end PRel

lemma PRel.anti {P : ℕ → Set (Set X)} (hmono : ∀ n, ∀ V ∈ P (n + 1), ∃ U ∈ P n, V ⊆ U)
    {k m : ℕ} (hkm : k ≤ m) {x y : X} (h : PRel P m x y) : PRel P k x y := by
  induction m, hkm using Nat.le_induction with
  | base => exact h
  | succ m hkm ih =>
    obtain ⟨V, hV, hx, hy⟩ := h
    obtain ⟨U, hU, hVU⟩ := hmono m V hV
    exact ih ⟨U, hU, hVU hx, hVU hy⟩

/-- The ultrametric attached to a sequence of partitions. -/
noncomputable def partDist (P : ℕ → Set (Set X)) (x y : X) : ℝ :=
  ⨆ n : ℕ, if PRel P n x y then 0 else (1 / 2 : ℝ) ^ n

lemma partDist_term_le (P : ℕ → Set (Set X)) (x y : X) (n : ℕ) :
    (if PRel P n x y then 0 else (1 / 2 : ℝ) ^ n) ≤ partDist P x y := by
  refine le_ciSup (f := fun n : ℕ => if PRel P n x y then (0 : ℝ) else (1 / 2 : ℝ) ^ n)
    ⟨1, ?_⟩ n
  rintro _ ⟨m, rfl⟩
  dsimp only
  split_ifs
  · norm_num
  · exact pow_le_one₀ (by norm_num) (by norm_num)

lemma partDist_nonneg (P : ℕ → Set (Set X)) (x y : X) : 0 ≤ partDist P x y := by
  refine (le_trans ?_ (partDist_term_le P x y 0))
  split_ifs <;> norm_num

lemma partDist_lt_iff {P : ℕ → Set (Set X)} (hP : ∀ n, IsOpenPartition (P n))
    (hmono : ∀ n, ∀ V ∈ P (n + 1), ∃ U ∈ P n, V ⊆ U) (x y : X) (m : ℕ) :
    partDist P x y < (1 / 2 : ℝ) ^ m ↔ PRel P m x y := by
  constructor
  · intro h
    by_contra hn
    have := partDist_term_le P x y m
    simp only [hn, if_false] at this
    linarith
  · intro h
    have hle : partDist P x y ≤ (1 / 2 : ℝ) ^ (m + 1) := by
      refine ciSup_le fun n => ?_
      split_ifs with hn
      · positivity
      · have : m + 1 ≤ n := by
          by_contra hlt
          exact hn (PRel.anti hmono (by omega) h)
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) this
    refine hle.trans_lt ?_
    rw [pow_succ]
    have : (0 : ℝ) < (1 / 2) ^ m := by positivity
    linarith

lemma partDist_symm {P : ℕ → Set (Set X)} (x y : X) : partDist P x y = partDist P y x := by
  unfold partDist
  congr 1
  funext n
  have : PRel P n x y ↔ PRel P n y x := ⟨PRel.symm, PRel.symm⟩
  simp only [this]

lemma partDist_self {P : ℕ → Set (Set X)} (hP : ∀ n, IsOpenPartition (P n)) (x : X) :
    partDist P x x = 0 := by
  refine le_antisymm (ciSup_le fun n => ?_) (partDist_nonneg P x x)
  simp only [PRel.refl hP n x, if_true, le_refl]

lemma partDist_ultra {P : ℕ → Set (Set X)} (hP : ∀ n, IsOpenPartition (P n)) (x y z : X) :
    partDist P x z ≤ max (partDist P x y) (partDist P y z) := by
  refine ciSup_le fun n => ?_
  split_ifs with h
  · exact (partDist_nonneg P x y).trans (le_max_left _ _)
  · by_cases h1 : PRel P n x y
    · have h2 : ¬ PRel P n y z := fun h2 => h (PRel.trans hP h1 h2)
      refine le_max_of_le_right ?_
      have := partDist_term_le P y z n
      simpa only [h2, if_false] using this
    · refine le_max_of_le_left ?_
      have := partDist_term_le P x y n
      simpa only [h1, if_false] using this

omit [MetricSpace X] in
/-- A metrizable ultraparacompact space carries a compatible ultrametric. -/
theorem exists_ultrametric_of_ultraparacompact [t : TopologicalSpace X]
    [UltraparacompactSpace X] (m0 : MetricSpace X)
    (h0 : m0.toUniformSpace.toTopologicalSpace = t) :
    ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = t ∧
      ∀ x y z : X, @dist X m.toDist x z ≤ max (@dist X m.toDist x y) (@dist X m.toDist y z) := by
  subst h0
  let := m0
  obtain ⟨P, hP, -, hmono, hfine⟩ := exists_partition_seq (X := X)
  have hdist : ∀ n x y, PRel P (n + 1) x y → dist x y < 2 * (1 / (n + 1 : ℝ)) := by
    rintro n x y ⟨V, hV, hx, hy⟩
    obtain ⟨c, hc⟩ := hfine n V hV
    have h1 := hc hx
    have h2 := hc hy
    rw [mem_ball] at h1 h2
    calc dist x y ≤ dist x c + dist y c := dist_triangle_right x y c
      _ < _ := by linarith
  have hnear : ∀ r : ℝ, 0 < r → ∃ n : ℕ, ∀ x y, PRel P (n + 1) x y → dist x y < r := by
    intro r hr
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hr)
    exact ⟨n, fun x y h => (hdist n x y h).trans (by linarith)⟩
  refine ⟨MetricSpace.ofDistTopology (partDist P) (partDist_self hP) partDist_symm ?_ ?_ ?_,
    rfl, partDist_ultra hP⟩
  · intro x y z
    exact (partDist_ultra hP x y z).trans (max_le_add_of_nonneg (partDist_nonneg P _ _)
      (partDist_nonneg P _ _))
  · intro s
    constructor
    · intro hs x hx
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hs x hx
      obtain ⟨n, hn⟩ := hnear r hr
      refine ⟨(1 / 2 : ℝ) ^ (n + 1), by positivity, fun y hy => hb ?_⟩
      rw [mem_ball, dist_comm]
      exact hn x y ((partDist_lt_iff hP hmono x y (n + 1)).1 hy)
    · intro h
      rw [isOpen_iff_mem_nhds]
      intro x hx
      obtain ⟨ε, hε, hs⟩ := h x hx
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      exact Filter.mem_of_superset (PRel.mem_nhds hP k x) fun y hy =>
        hs y (lt_trans ((partDist_lt_iff hP hmono x y k).2 hy) hk)
  · intro x y hxy
    by_contra hne
    obtain ⟨n, hn⟩ := hnear (dist x y) (dist_pos.2 hne)
    have : PRel P (n + 1) x y := by
      rw [← partDist_lt_iff hP hmono]
      rw [hxy]; positivity
    exact lt_irrefl _ (hn x y this)

end

end PiBase
