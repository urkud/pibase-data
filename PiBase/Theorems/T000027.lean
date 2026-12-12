module

public import Mathlib

/-!
# T000027: Weakly locally compact ∧ $R_1$ ⇒ Completely regular
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Weakly locally compact ∧ $R_1$ ⇒ Completely regular

Proof adapted from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T27/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000027]
theorem completelyRegularSpace_of_weaklyLocallyCompactSpace_of_r1Space (X : Type*)
    [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [R1Space X] :
    CompletelyRegularSpace X := by
  have : R1Space (OnePoint X) := by
    have key : ∀ z : X, Disjoint (𝓝 (OnePoint.some z)) (𝓝 OnePoint.infty) := fun z ↦ by
      rw [OnePoint.nhds_infty_eq, disjoint_sup_right, OnePoint.nhds_coe_eq,
        coclosedCompact_eq_cocompact, disjoint_map OnePoint.coe_injective,
        ← principal_singleton, disjoint_principal_right, OnePoint.compl_infty]
      exact ⟨disjoint_nhds_cocompact z, range_mem_map⟩
    refine ⟨fun x y ↦ ?_⟩
    induction x using OnePoint.rec <;> induction y using OnePoint.rec
    · exact .inl le_rfl
    · exact .inr (key _).symm
    · exact .inr (key _)
    · rw [OnePoint.nhds_coe_eq, OnePoint.nhds_coe_eq, disjoint_map OnePoint.coe_injective,
        OnePoint.specializes_coe]
      apply specializes_or_disjoint_nhds
  exact OnePoint.isOpenEmbedding_coe.isInducing.completelyRegularSpace

end PiBase
