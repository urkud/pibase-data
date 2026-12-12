module

public import Mathlib

/-!
# T000302: Countable ∧ Compact ∧ $R_1$ ⇒ Pseudometrizable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countable ∧ Compact ∧ $R_1$ ⇒ Pseudometrizable -/
@[pibase topology T000302]
theorem pseudoMetrizableSpace_of_countable_of_compactSpace_of_r1Space (X : Type*)
    [TopologicalSpace X] [Countable X] [CompactSpace X] [R1Space X] :
    TopologicalSpace.PseudoMetrizableSpace X := by
  have key : ∀ (Y : Type u_1) [TopologicalSpace Y] [Countable Y] [CompactSpace Y] [T2Space Y],
      PseudoMetrizableSpace Y := by
    intro Y _ _ _ _
    have : ∀ p : Y × Y, ∃ f : C(Y, ℝ), p.1 ≠ p.2 → f p.1 = 0 ∧ f p.2 = 1 := by
      intro p
      by_cases h : p.1 = p.2
      · exact ⟨0, fun h' ↦ absurd h h'⟩
      · obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
          isClosed_singleton (disjoint_singleton.2 h)
        exact ⟨f, fun _ ↦ ⟨hf0 rfl, hf1 rfl⟩⟩
    choose f hf using this
    let F : Y → (Y × Y → ℝ) := fun y p ↦ f p y
    have hF : Continuous F := continuous_pi fun p ↦ (f p).continuous
    have hinj : Function.Injective F := by
      intro x y hxy
      by_contra h
      have := congrFun hxy (x, y)
      simp only [F, (hf (x, y) h).1, (hf (x, y) h).2] at this
      exact zero_ne_one this
    exact (hF.isClosedEmbedding hinj).isInducing.pseudoMetrizableSpace
  have : Countable (SeparationQuotient X) := SeparationQuotient.surjective_mk.countable
  have : CompactSpace (SeparationQuotient X) :=
    SeparationQuotient.surjective_mk.compactSpace continuous_quot_mk
  have := key (SeparationQuotient X)
  exact SeparationQuotient.isInducing_mk.pseudoMetrizableSpace

end PiBase
