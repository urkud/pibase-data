module

public import Mathlib
public import PiBase.Properties.Common

/-!
# Open subsets of `ℝⁿ` embed as open subsets of the half-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- An open embedding `ℝⁿ → ℝⁿ` with range inside the closed half-space. -/
lemma exists_isOpenEmbedding_range_subset_halfSpace (n : ℕ) :
    ∃ φ : (Fin n → ℝ) → (Fin n → ℝ), IsOpenEmbedding φ ∧ range φ ⊆ halfSpace n := by
  classical
  let g : Fin n → ℝ → ℝ := fun i => if i.val + 1 = n then Real.exp else id
  have hg : ∀ i, IsOpenEmbedding (g i) := by
    intro i
    by_cases h : i.val + 1 = n
    · simp only [g, h, ite_true]
      exact Real.isOpenEmbedding_exp
    · simp only [g, h, ite_false]
      exact IsOpenEmbedding.id
  refine ⟨Pi.map g, ?_, ?_⟩
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (Continuous.piMap fun i => (hg i).continuous) ?_ ?_
    · intro x y hxy
      funext i
      exact (hg i).injective (congrFun hxy i)
    · exact IsOpenMap.piMap (fun i => (hg i).isOpenMap) (by rw [cofinite_eq_bot]; simp)
  · rintro _ ⟨x, rfl⟩ i hi
    simp [g, hi, Real.exp_nonneg]

/-- An open subset of `ℝⁿ` is homeomorphic to an open subset of the half-space. -/
lemma exists_isOpen_halfSpace_homeomorph (n : ℕ) (V : Set (Fin n → ℝ)) (hV : IsOpen V) :
    ∃ W : Set (halfSpace n), IsOpen W ∧ Nonempty (V ≃ₜ W) := by
  obtain ⟨φ, hφ, hr⟩ := exists_isOpenEmbedding_range_subset_halfSpace n
  let ψ : V → halfSpace n := fun v => ⟨φ v, hr ⟨v, rfl⟩⟩
  have hψ : IsEmbedding ψ := by
    refine IsEmbedding.of_comp (f := ψ) (g := Subtype.val) ?_ continuous_subtypeVal ?_
    · exact Continuous.subtype_mk (hφ.continuous.comp continuous_subtypeVal) _
    · exact hφ.isEmbedding.comp hV.isOpenEmbedding_subtypeVal.isEmbedding
  refine ⟨range ψ, ?_, ⟨hψ.toHomeomorph⟩⟩
  have : range ψ = Subtype.val ⁻¹' (φ '' V) := by
    ext z
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨v, v.2, rfl⟩
    · rintro ⟨v, hv, h⟩; exact ⟨⟨v, hv⟩, Subtype.ext h⟩
  rw [this]
  exact (hφ.isOpenMap _ hV).preimage continuous_subtypeVal

end PiBase
