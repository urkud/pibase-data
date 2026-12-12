module

public import Mathlib
public import PiBase.Properties.CorsonCompactSpace
public import PiBase.Properties.EmbedsInWGroup

/-!
# T000477: Corson compact ⇒ Embeds in a topological $W$-group
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Function

namespace PiBase

universe u

/-- A subspace of `Γ → ℝ` consisting of functions with countable support (e.g., a subspace of
the Σ-product) is a $W$-space. -/
theorem wSpace_subtype_of_countable_support {Γ : Type*} (p : (Γ → ℝ) → Prop)
    (hp : ∀ g, p g → (support g).Countable) : WSpace {g : Γ → ℝ // p g} := by
  refine ⟨fun x ↦ ?_⟩
  choose c hc using fun g : {g : Γ → ℝ // p g} ↦ countable_iff_exists_injOn.1 (hp g.1 g.2)
  let F : (n : ℕ) → (Fin n → {g : Γ → ℝ // p g}) → Set Γ := fun n h ↦
    ⋃ g ∈ insert x (range h), {α | α ∈ support g.1 ∧ c g α < n}
  have hF : ∀ n h, (F n h).Finite := fun n h ↦ by
    refine ((finite_range h).insert x).biUnion fun g _ ↦ ?_
    refine Finite.of_finite_image ((finite_Iio n).subset ?_) ((hc g).mono fun α hα ↦ hα.1)
    rintro _ ⟨α, hα, rfl⟩
    exact hα.2
  refine ⟨fun n h ↦ {z | ∀ α ∈ F n h, |z.1 α - x.1 α| < 1 / (n + 1)}, fun n h ↦ ?_,
    fun y hy ↦ ?_⟩
  · refine ((hF n h).eventually_all).2 fun α _ ↦ ?_
    have hc : Continuous fun z : {g : Γ → ℝ // p g} ↦ z.1 α :=
      (continuous_apply α).comp continuous_subtypeVal
    filter_upwards [hc.continuousAt.eventually (Metric.ball_mem_nhds (x.1 α)
      (by positivity : (0 : ℝ) < 1 / (n + 1)))] with z hz
    rwa [Real.dist_eq] at hz
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  intro α
  have key : (∃ M, ∀ n ≥ M, α ∈ F n (fun i ↦ y i)) ∨ ∀ n, (y n).1 α = x.1 α := by
    by_cases hx : α ∈ support x.1
    · exact .inl ⟨c x α + 1, fun n hn ↦ mem_iUnion₂.2 ⟨x, mem_insert _ _, hx, by omega⟩⟩
    by_cases hy' : ∃ i, α ∈ support (y i).1
    · obtain ⟨i, hi⟩ := hy'
      refine .inl ⟨max (i + 1) (c (y i) α + 1), fun n hn ↦ mem_iUnion₂.2 ⟨y i, ?_, hi, by omega⟩⟩
      exact mem_insert_of_mem _ ⟨⟨i, by omega⟩, rfl⟩
    push Not at hy'
    refine .inr fun n ↦ ?_
    rw [notMem_support.1 hx, notMem_support.1 (hy' n)]
  rcases key with ⟨M, hM⟩ | h
  · refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨max M N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    refine ((hy n) α (hM n (le_of_max_le_left hn))).trans_le ?_ |>.trans hN
    gcongr
    exact_mod_cast le_of_max_le_right hn
  · simp only [h]
    exact tendsto_const_nhds

/-- The Σ-product of real lines, as an additive subgroup of `Γ → ℝ`. -/
def sigmaProductReal (Γ : Type*) : AddSubgroup (Γ → ℝ) where
  carrier := {g | (support g).Countable}
  zero_mem' := by simp
  add_mem' {f g} hf hg := (hf.union hg).mono (support_add f g)
  neg_mem' {f} hf := by simpa [support_neg] using hf

/-- Corson compact ⇒ Embeds in a topological $W$-group -/
@[pibase topology T000477]
theorem embedsInWGroup_of_corsonCompactSpace (X : Type u) [TopologicalSpace X]
    [CorsonCompactSpace X] :
    EmbedsInWGroup X := by
  obtain ⟨Γ, f, hf, hcount⟩ := CorsonCompactSpace.exists_embedding (X := X)
  have hW : WSpace (sigmaProductReal Γ) :=
    wSpace_subtype_of_countable_support (· ∈ sigmaProductReal Γ) fun _ h ↦ h
  refine ⟨⟨Multiplicative (sigmaProductReal Γ), inferInstance, ⟨inferInstance, inferInstance⟩,
    inferInstanceAs (WSpace (sigmaProductReal Γ)),
    fun x ↦ Multiplicative.ofAdd ⟨f x, hcount x⟩, ?_⟩⟩
  exact hf.codRestrict (sigmaProductReal Γ : Set (Γ → ℝ)) hcount

end PiBase
