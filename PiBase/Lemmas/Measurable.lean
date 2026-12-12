module

public import Mathlib
public import PiBase.Properties.CardinalityLtMeasurable

/-!
# Measurable cardinals are strong limits

For a type `α` of measurable cardinality (see `IsMeasurableCardinalType`), `2 ^ c < #α`
whenever `c < #α`; in particular `𝔠 < #α`.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase

universe u

/-- A measurable cardinal `κ` is a strong limit: `2 ^ c < κ` for `c < κ`. -/
theorem two_pow_lt_of_isMeasurableCardinalType {α : Type u}
    (h : IsMeasurableCardinalType α)
    {c : Cardinal.{u}} (hc : c < #α) : 2 ^ c < #α := by
  classical
  induction c using Cardinal.inductionOn with | _ β
  obtain ⟨-, U, hfree, hcomp⟩ := h
  by_contra! hle
  rw [← Cardinal.mk_set] at hle
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 hle
  let A : β → Set α := fun b ↦ if {a | b ∈ e a} ∈ U then {a | b ∈ e a} else {a | b ∉ e a}
  have hA : ∀ b, A b ∈ U := fun b ↦ by
    by_cases hb : {a | b ∈ e a} ∈ U
    · simp only [A, ite_eq_left hb]; exact hb
    · simp only [A, ite_eq_right hb]; exact Ultrafilter.compl_mem_iff_notMem.2 hb
  have hI := hcomp (range A) (Cardinal.mk_range_le.trans_lt hc) (forall_mem_range.2 hA)
  obtain ⟨a, ha⟩ := U.nonempty_of_mem hI
  refine hfree a (Filter.mem_of_superset hI fun a' ha' ↦ e.injective (Set.ext fun b ↦ ?_))
  have h1 := ha (A b) (mem_range_self b)
  have h2 := ha' (A b) (mem_range_self b)
  simp only [A] at h1 h2
  split_ifs at h1 h2 <;> simp_all

/-- A measurable cardinal is larger than the continuum. -/
theorem continuum_lt_of_isMeasurableCardinalType {α : Type u} (h : IsMeasurableCardinalType α) :
    𝔠 < #α := by
  rw [← Cardinal.two_power_aleph0]
  exact two_pow_lt_of_isMeasurableCardinalType h h.1

end PiBase
