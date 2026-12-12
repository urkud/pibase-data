module

public import Mathlib
public import PiBase.Properties.StronglyZeroDimensionalSpace
public import PiBase.Properties.ZeroDimensionalSpace

/-!
# T000464: Strongly zero-dimensional ∧ Completely regular ⇒ Zero dimensional
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Strongly zero-dimensional ∧ Completely regular ⇒ Zero dimensional -/
@[pibase topology T000464]
theorem zeroDimensionalSpace_of_stronglyZeroDimensionalSpace_of_completelyRegularSpace (X : Type*)
    [TopologicalSpace X] [StronglyZeroDimensionalSpace X] [CompletelyRegularSpace X] :
    ZeroDimensionalSpace X := by
  refine ⟨isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.isOpen) fun x U hxU hU ↦ ?_⟩
  obtain ⟨f, hf, hfx, hf1⟩ := CompletelyRegularSpace.completely_regular x Uᶜ hU.isClosed_compl
    (fun h ↦ h hxU)
  let F : C(X, ℝ) := ⟨fun z ↦ (f z : ℝ), continuous_subtypeVal.comp hf⟩
  let G : C(X, ℝ) := ⟨fun z ↦ (f z : ℝ) - 1, (continuous_subtypeVal.comp hf).sub continuous_const⟩
  have hd : Disjoint (F ⁻¹' {0}) (G ⁻¹' {0}) := by
    rw [Set.disjoint_left]
    intro z h1 h2
    simp [F, G] at h1 h2
    rw [h1] at h2; norm_num at h2
  obtain ⟨V, W, hV, -, hFV, hGW, hVW⟩ := StronglyZeroDimensionalSpace.exists_clopen F G hd
  refine ⟨V, hV, hFV (by simp [F, hfx]), fun z hzV ↦ ?_⟩
  by_contra hzU
  have : z ∈ W := hGW (by simp [G, hf1 hzU])
  exact Set.disjoint_left.1 hVW hzV this

end PiBase
