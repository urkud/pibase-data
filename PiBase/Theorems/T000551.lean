module

public import Mathlib
public import PiBase.Properties.CardinalityEqAlephOne
public import PiBase.Properties.HereditarilyConnectedSpace
public import PiBase.Properties.LocallyCountableSpace
public import PiBase.Lemmas.HereditarilyConnected

/-!
# T000551: Hereditarily connected ∧ Locally countable ∧ ¬Countable ⇒ Cardinality $=\aleph_1$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase

/-- Hereditarily connected ∧ Locally countable ∧ ¬Countable ⇒ Cardinality $=\aleph_1$ -/
@[pibase topology T000551]
theorem cardinalityEqAlephOne_of_hereditarilyConnectedSpace_of_locallyCountableSpace_of_not_countable
    (X : Type*) [TopologicalSpace X] [HereditarilyConnectedSpace X] [LocallyCountableSpace X]
    (h : ¬Countable X) :
    CardinalityEqAlephOne X := by
  have hB := LocallyCountableSpace.isTopologicalBasis (X := X)
  have hU : ∀ x : X, ∃ U : Set X, (IsOpen U ∧ U.Countable) ∧ x ∈ U := fun x ↦ by
    obtain ⟨U, hU, hxU, -⟩ := hB.exists_subset_of_mem_open (mem_univ x) isOpen_univ
    exact ⟨U, hU, hxU⟩
  choose U hU hxU using hU
  have h1 : ℵ₁ ≤ #X := by
    rw [← succ_aleph0]
    exact Order.succ_le_of_lt (lt_of_not_ge fun h' ↦ h (mk_le_aleph0_iff.1 h'))
  obtain ⟨Y, hY⟩ := le_mk_iff_exists_set.1 h1
  have hW : ⋃ y : Y, U y = Set.univ := by
    refine Set.eq_univ_of_forall fun z ↦ by_contra fun hz ↦ ?_
    simp only [mem_iUnion, not_exists] at hz
    have hYz : Y ⊆ U z := fun y hy ↦ by
      rcases HereditarilyConnectedSpace.isOpen_total (hU y).1 (hU z).1 with h' | h'
      · exact h' (hxU y)
      · exact absurd (h' (hxU z)) (hz ⟨y, hy⟩)
    have := ((hU z).2.mono hYz).le_aleph0
    rw [hY] at this
    exact absurd this (not_le.2 aleph0_lt_aleph_one)
  refine ⟨le_antisymm ?_ h1⟩
  calc #X = #(⋃ y : Y, U y) := by rw [hW, Cardinal.mk_univ]
    _ ≤ #Y * ⨆ y : Y, #(U y) := mk_iUnion_le _
    _ ≤ ℵ₁ * ℵ₀ := by
      rw [hY]
      gcongr
      exact ciSup_le' fun y ↦ (hU y).2.le_aleph0
    _ = ℵ₁ := Cardinal.mul_eq_left (aleph0_le_aleph 1) aleph0_lt_aleph_one.le aleph0_ne_zero

end PiBase
