module

public import Mathlib
public import PiBase.Lemmas.Cardinality
public import PiBase.Properties.CardinalityLeContinuum

/-!
# T000405: $T_2$ ∧ Lindelöf ∧ First countable ⇒ Cardinality $\leq\mathfrak c$

This is Arhangel'skii's theorem. We use the usual closing-off argument of length `ω₁`.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal Ordinal

namespace PiBase

universe u

namespace T000405

variable {X : Type u} [TopologicalSpace X] [Nonempty X]

/-- A point outside of `⋃ n, bas (c n).1 (c n).2`, if there is one. -/
noncomputable def pick (bas : X → ℕ → Set X) (c : ℕ → X × ℕ) : X :=
  Classical.epsilon fun q ↦ q ∉ ⋃ n, bas (c n).1 (c n).2

/-- The stages of the closing-off argument. -/
noncomputable def stage (bas : X → ℕ → Set X) (x₀ : X) (α : Ordinal.{u}) : Set X :=
  closure ({x₀} ∪ ⋃ β : Iio α, stage bas x₀ β) ∪
    pick bas '' {c | ∀ n, (c n).1 ∈ closure ({x₀} ∪ ⋃ β : Iio α, stage bas x₀ β)}
termination_by α
decreasing_by all_goals exact β.2

/-- The set that is closed off at stage `α`. -/
noncomputable def base (bas : X → ℕ → Set X) (x₀ : X) (α : Ordinal.{u}) : Set X :=
  {x₀} ∪ ⋃ β : Iio α, stage bas x₀ β

variable (bas : X → ℕ → Set X) (x₀ : X)

lemma stage_eq (α : Ordinal.{u}) :
    stage bas x₀ α = closure (base bas x₀ α) ∪
      pick bas '' {c | ∀ n, (c n).1 ∈ closure (base bas x₀ α)} := by
  rw [stage]; rfl

lemma closure_base_subset_stage (α : Ordinal.{u}) :
    closure (base bas x₀ α) ⊆ stage bas x₀ α := by
  rw [stage_eq]; exact subset_union_left

lemma stage_subset_base {α β : Ordinal.{u}} (h : β < α) : stage bas x₀ β ⊆ base bas x₀ α :=
  (subset_iUnion (fun γ : Iio α ↦ stage bas x₀ γ) ⟨β, h⟩).trans subset_union_right

lemma mem_stage (α : Ordinal.{u}) : x₀ ∈ stage bas x₀ α :=
  closure_base_subset_stage bas x₀ α (subset_closure (Or.inl rfl))

lemma closure_stage_subset {α β : Ordinal.{u}} (h : β < α) :
    closure (stage bas x₀ β) ⊆ stage bas x₀ α :=
  (closure_mono (stage_subset_base bas x₀ h)).trans (closure_base_subset_stage bas x₀ α)

lemma stage_mono {α β : Ordinal.{u}} (h : β ≤ α) : stage bas x₀ β ⊆ stage bas x₀ α := by
  rcases h.lt_or_eq with h | rfl
  · exact subset_closure.trans (closure_stage_subset bas x₀ h)
  · exact le_rfl

lemma pick_mem_stage {α β : Ordinal.{u}} (h : β < α) {c : ℕ → X × ℕ}
    (hc : ∀ n, (c n).1 ∈ stage bas x₀ β) : pick bas c ∈ stage bas x₀ α := by
  rw [stage_eq]
  exact Or.inr ⟨c, fun n ↦ subset_closure (stage_subset_base bas x₀ h (hc n)), rfl⟩

omit [Nonempty X] in
lemma mk_closure_le [FrechetUrysohnSpace X] [T2Space X] {s : Set X} (hs : #s ≤ 𝔠) :
    #(closure s) ≤ 𝔠 := by
  have : USSpace X := ⟨fun _ _ _ hx hy ↦ tendsto_nhds_unique hx hy⟩
  rw [← seqClosure_eq_closure]
  exact mk_seqClosure_le_continuum hs

lemma mk_stage_le [FrechetUrysohnSpace X] [T2Space X] {α : Ordinal.{u}} (hα : α < ω₁) :
    #(stage bas x₀ α) ≤ 𝔠 := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
  have hB : #(base bas x₀ α) ≤ 𝔠 := by
    refine (mk_union_le _ _).trans ?_
    rw [← continuum_add_self]
    refine add_le_add (by simpa using one_le_aleph0.trans aleph0_le_continuum) ?_
    rw [← lift_le_continuum.{u, u + 1}]
    refine (mk_iUnion_le_lift _).trans ?_
    rw [← aleph0_mul_continuum]
    refine mul_le_mul' ?_ (ciSup_le' fun β ↦ ?_)
    · rw [← lift_aleph0.{u, u + 1}, Cardinal.lift_le, mk_le_aleph0_iff, countable_coe_iff]
      exact countable_Iio_of_lt_omega_one hα
    · exact lift_le_continuum.2 (ih β β.2 (β.2.trans hα))
  have hC := mk_closure_le hB
  rw [stage_eq]
  refine (mk_union_le _ _).trans ?_
  rw [← continuum_add_self]
  refine add_le_add hC (mk_image_le.trans ?_)
  set S := {c : ℕ → X × ℕ | ∀ n, (c n).1 ∈ closure (base bas x₀ α)}
  let f : S → ℕ → closure (base bas x₀ α) × ℕ := fun c n ↦ (⟨(c.1 n).1, c.2 n⟩, (c.1 n).2)
  have hf : Function.Injective f := by
    intro c d hcd
    ext n : 2
    have := congrFun hcd n
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at this
    exact Prod.ext this.1 this.2
  refine (mk_le_of_injective hf).trans (mk_nat_arrow_le_continuum ?_)
  rw [mk_prod, mk_nat, lift_aleph0, ← continuum_mul_aleph0]
  exact mul_le_mul' (lift_le_continuum.2 hC) le_rfl

end T000405

open T000405 in
/-- $T_2$ ∧ Lindelöf ∧ First countable ⇒ Cardinality $\leq\mathfrak c$ -/
@[pibase topology T000405]
theorem cardinalityLeContinuum_of_t2Space_of_lindelofSpace_of_firstCountableTopology (X : Type*)
    [TopologicalSpace X] [T2Space X] [LindelofSpace X] [FirstCountableTopology X] :
    CardinalityLeContinuum X := by
  refine ⟨?_⟩
  rcases isEmpty_or_nonempty X with hX | hne
  · simp
  obtain ⟨x₀⟩ := id hne
  have hbas : ∀ x : X, ∃ u : ℕ → Set X, (𝓝 x).HasAntitoneBasis u :=
    fun x ↦ (𝓝 x).exists_antitone_basis
  choose bas hbas using hbas
  set F : Set X := ⋃ α : Iio ω₁, stage bas x₀ α
  have hseq : ∀ e : ℕ → X, (∀ n, e n ∈ F) →
      ∃ γ < ω₁, ∀ n, e n ∈ stage bas x₀ γ := by
    intro e he
    have : ∀ n, ∃ α : Iio ω₁, e n ∈ stage bas x₀ α := fun n ↦ mem_iUnion.1 (he n)
    choose β hβ using this
    exact ⟨⨆ n, (β n : Ordinal), Ordinal.iSup_lt_omega_one fun n ↦ (β n).2, fun n ↦
      stage_mono bas x₀ (Ordinal.le_iSup (fun n ↦ (β n : Ordinal)) n) (hβ n)⟩
  have hFc : IsClosed F := by
    refine closure_subset_iff_isClosed.1 fun x hx ↦ ?_
    obtain ⟨e, he, hex⟩ := mem_closure_iff_seq_limit.1 hx
    obtain ⟨γ, hγ, hγe⟩ := hseq e he
    refine mem_iUnion.2 ⟨⟨γ + 1, (isSuccLimit_omega 1).add_one_lt hγ⟩,
      closure_stage_subset bas x₀ (lt_add_one γ) ?_⟩
    exact mem_closure_of_tendsto hex (Eventually.of_forall hγe)
  have hFu : F = Set.univ := by
    refine eq_univ_of_forall fun p ↦ ?_
    by_contra hp
    have hN : ∀ x, x ≠ p → ∃ n, p ∉ bas x n := by
      intro x hx
      obtain ⟨n, -, hn⟩ := (hbas x).toHasBasis.mem_iff.1 (isOpen_compl_singleton.mem_nhds hx)
      exact ⟨n, fun h ↦ hn h rfl⟩
    choose! N hN using hN
    obtain ⟨t, htc, htF, hFt⟩ := hFc.isLindelof.elim_nhds_subcover (fun x ↦ bas x (N x))
      fun x _ ↦ (hbas x).mem (N x)
    have hx₀ : x₀ ∈ F := mem_iUnion.2 ⟨⟨0, omega_pos 1⟩, mem_stage bas x₀ 0⟩
    obtain ⟨e, rfl⟩ := htc.exists_eq_range (by
      obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 (hFt hx₀)
      exact ⟨x, hx⟩)
    have heF : ∀ n, e n ∈ F := fun n ↦ htF _ (mem_range_self n)
    obtain ⟨γ, hγ, hγe⟩ := hseq e heF
    set c : ℕ → X × ℕ := fun n ↦ (e n, N (e n))
    have hpick : pick bas c ∈ F := mem_iUnion.2 ⟨⟨γ + 1, (isSuccLimit_omega 1).add_one_lt hγ⟩,
      pick_mem_stage bas x₀ (lt_add_one γ) (c := c) hγe⟩
    have hspec : pick bas c ∉ ⋃ n, bas (c n).1 (c n).2 := by
      refine Classical.epsilon_spec (p := fun q ↦ q ∉ ⋃ n, bas (c n).1 (c n).2) ⟨p, ?_⟩
      simp only [mem_iUnion, not_exists, c]
      exact fun n ↦ hN _ (fun h ↦ hp (h ▸ heF n))
    obtain ⟨x, ⟨n, rfl⟩, hx⟩ := mem_iUnion₂.1 (hFt hpick)
    exact hspec (mem_iUnion.2 ⟨n, hx⟩)
  rw [← mk_univ, ← hFu, ← lift_le_continuum.{u_1, u_1 + 1}]
  refine (mk_iUnion_le_lift _).trans ?_
  rw [← continuum_mul_self]
  refine mul_le_mul' ?_ (ciSup_le' fun α ↦ lift_le_continuum.2 (mk_stage_le bas x₀ α.2))
  rw [Ordinal.cardinalMk_Iio, Cardinal.lift_lift, card_omega, lift_le_continuum]
  exact aleph_one_le_continuum

end PiBase
