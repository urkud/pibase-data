module

public import Mathlib
public import PiBase.Properties.CardinalityGeThree
public import PiBase.Properties.HasDispersionPoint

/-!
# T000449: Has a dispersion point ∧ Cardinality $\geq 3$ ⇒ $T_0$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a dispersion point ∧ Cardinality $\geq 3$ ⇒ $T_0$ -/
@[pibase topology T000449]
theorem t0Space_of_hasDispersionPoint_of_cardinalityGeThree (X : Type*) [TopologicalSpace X]
    [HasDispersionPoint X] [CardinalityGeThree X] :
    T0Space X := by
  classical
  obtain ⟨p, hp⟩ := HasDispersionPoint.exists_dispersionPoint (X := X)
  have key1 : ∀ x y : X, Inseparable x y → x ≠ p → y ≠ p → x = y := by
    intro x y hxy hx hy
    have h := (isPreconnected_singleton (x := (⟨x, hx⟩ : ({p}ᶜ : Set X)))).closure.subsingleton
    have hy' : (⟨y, hy⟩ : ({p}ᶜ : Set X)) ∈ closure {⟨x, hx⟩} := by
      rw [← specializes_iff_mem_closure]
      exact (Topology.IsInducing.subtypeVal.inseparable_iff (x := (⟨x, hx⟩ : ({p}ᶜ : Set X)))
        (y := ⟨y, hy⟩)).1 hxy |>.specializes
    exact congrArg Subtype.val (h (subset_closure rfl) hy')
  have key2 : ∀ y : X, Inseparable p y → p ≠ y → False := by
    intro y hpy hne
    let r : X → ({p}ᶜ : Set X) := fun z ↦ if h : z = p then ⟨y, hne.symm⟩ else ⟨z, h⟩
    have hr : Continuous r := by
      rw [Topology.IsInducing.subtypeVal.continuous_iff]
      refine continuous_def.2 fun U hU ↦ ?_
      convert hU using 1
      ext z
      by_cases hz : z = p
      · subst hz; simp [r, hpy.mem_open_iff hU]
      · simp [r, hz]
    have hsurj : range r = univ := by
      refine eq_univ_of_forall fun z ↦ ⟨z, ?_⟩
      simp [r, show (z : X) ≠ p from z.2]
    have hs := (isPreconnected_range hr).subsingleton
    rw [hsurj] at hs
    obtain ⟨z, hz⟩ : ∃ z : X, z ≠ p ∧ z ≠ y := by
      by_contra! H
      have hsub : (univ : Set X) ⊆ {p, y} := fun z _ ↦ by
        by_cases h : z = p
        · exact Or.inl h
        · exact Or.inr (H z h)
      have h3 := CardinalityGeThree.le (X := X)
      have := (Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_insert_le)
      rw [Cardinal.mk_univ, Cardinal.mk_singleton] at this
      have : (3 : Cardinal) ≤ 1 + 1 := h3.trans this
      norm_num at this
    have := hs (mem_univ (⟨z, hz.1⟩ : ({p}ᶜ : Set X))) (mem_univ ⟨y, hne.symm⟩)
    exact hz.2 (congrArg Subtype.val this)
  refine t0Space_iff_inseparable X |>.2 fun x y hxy ↦ ?_
  by_contra hne
  by_cases hx : x = p
  · subst hx; exact key2 y hxy hne
  by_cases hy : y = p
  · subst hy; exact key2 x hxy.symm (Ne.symm hne)
  exact hne (key1 x y hxy hx hy)

end PiBase
