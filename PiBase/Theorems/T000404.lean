module

public import Mathlib
public import PiBase.Lemmas.Cardinality
public import PiBase.Properties.CardinalityLeContinuum
public import PiBase.Properties.DensityLeContinuum
public import PiBase.Properties.USSpace

/-!
# T000404: Sequential ∧ US ∧ Density $\leq\mathfrak c$ ⇒ Cardinality $\leq\mathfrak c$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal Ordinal

namespace PiBase

universe u

namespace T000404

variable {X : Type u} [TopologicalSpace X]

/-- Transfinite iteration of the sequential closure, starting at `D`. -/
noncomputable def iterSeqClosure (D : Set X) (α : Ordinal.{u}) : Set X :=
  D ∪ ⋃ β : Iio α, seqClosure (iterSeqClosure D β)
termination_by α
decreasing_by exact β.2

lemma iterSeqClosure_eq (D : Set X) (α : Ordinal.{u}) :
    iterSeqClosure D α = D ∪ ⋃ β : Iio α, seqClosure (iterSeqClosure D β) := by
  rw [iterSeqClosure]

lemma seqClosure_subset_iterSeqClosure (D : Set X) {α β : Ordinal.{u}} (h : β < α) :
    seqClosure (iterSeqClosure D β) ⊆ iterSeqClosure D α := by
  rw [iterSeqClosure_eq D α]
  exact (subset_iUnion (fun γ : Iio α ↦ seqClosure (iterSeqClosure D γ)) ⟨β, h⟩).trans
    subset_union_right

lemma iterSeqClosure_mono (D : Set X) {α β : Ordinal.{u}} (h : β ≤ α) :
    iterSeqClosure D β ⊆ iterSeqClosure D α := by
  rw [iterSeqClosure_eq D α, iterSeqClosure_eq D β]
  refine union_subset_union_right _ (iUnion_subset fun γ ↦ ?_)
  exact subset_iUnion (fun γ : Iio α ↦ seqClosure (iterSeqClosure D γ))
    ⟨γ, lt_of_lt_of_le γ.2 h⟩

lemma mk_iterSeqClosure_le [USSpace X] {D : Set X} (hD : #D ≤ 𝔠) {α : Ordinal.{u}}
    (hα : α < ω₁) : #(iterSeqClosure D α) ≤ 𝔠 := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
  rw [iterSeqClosure_eq]
  refine (mk_union_le _ _).trans ?_
  rw [← continuum_add_self]
  refine add_le_add hD ?_
  rw [← lift_le_continuum.{u, u + 1}]
  refine (mk_iUnion_le_lift _).trans ?_
  rw [← aleph0_mul_continuum]
  refine mul_le_mul' ?_ (ciSup_le' fun β ↦ ?_)
  · rw [← lift_aleph0.{u, u + 1}, Cardinal.lift_le, mk_le_aleph0_iff, countable_coe_iff]
    exact countable_Iio_of_lt_omega_one hα
  · exact lift_le_continuum.2 (mk_seqClosure_le_continuum (ih β β.2 (β.2.trans hα)))

end T000404

open T000404 in
/-- Sequential ∧ US ∧ Density $\leq\mathfrak c$ ⇒ Cardinality $\leq\mathfrak c$ -/
@[pibase topology T000404]
theorem cardinalityLeContinuum_of_sequentialSpace_of_usSpace_of_densityLeContinuum (X : Type*)
    [TopologicalSpace X] [SequentialSpace X] [USSpace X] [DensityLeContinuum X] :
    CardinalityLeContinuum X := by
  obtain ⟨D, hDd, hD⟩ := DensityLeContinuum.exists_dense (X := X)
  set E : Set X := ⋃ α : Iio ω₁, iterSeqClosure D α
  have hE : IsSeqClosed E := by
    intro u x hu hx
    have : ∀ n, ∃ α : Iio ω₁, u n ∈ iterSeqClosure D α := fun n ↦ mem_iUnion.1 (hu n)
    choose β hβ using this
    set γ := ⨆ n, (β n : Ordinal)
    have hγ : γ < ω₁ := Ordinal.iSup_lt_omega_one fun n ↦ (β n).2
    have hsucc : γ + 1 < ω₁ := (isSuccLimit_omega 1).add_one_lt hγ
    refine mem_iUnion.2 ⟨⟨γ + 1, hsucc⟩, seqClosure_subset_iterSeqClosure D
      (lt_add_one γ) ⟨u, fun n ↦ ?_, hx⟩⟩
    exact iterSeqClosure_mono D (Ordinal.le_iSup (fun n ↦ (β n : Ordinal)) n) (hβ n)
  have hDE : D ⊆ E := fun x hx ↦ mem_iUnion.2 ⟨⟨0, omega_pos 1⟩, by
    rw [iterSeqClosure_eq]; exact Or.inl hx⟩
  have hEu : E = Set.univ := by
    rw [← hE.isClosed.closure_eq, eq_univ_iff_forall]
    exact fun x ↦ closure_mono hDE (hDd x)
  refine ⟨?_⟩
  rw [← mk_univ, ← hEu, ← lift_le_continuum.{u_1, u_1 + 1}]
  refine (mk_iUnion_le_lift _).trans ?_
  rw [← continuum_mul_self]
  refine mul_le_mul' ?_ (ciSup_le' fun α ↦ lift_le_continuum.2 (mk_iterSeqClosure_le hD α.2))
  rw [cardinalMk_Iio, Cardinal.lift_lift, card_omega, lift_le_continuum]
  exact aleph_one_le_continuum

end PiBase
