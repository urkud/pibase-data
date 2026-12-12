module

public import Mathlib
public import PiBase.Properties.FunctionallyHausdorffSpace
public import PiBase.Properties.StronglyZeroDimensionalSpace

/-!
# T000768: Functionally Hausdorff ∧ Strongly zero-dimensional ⇒ Totally separated
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Functionally Hausdorff ∧ Strongly zero-dimensional ⇒ Totally separated -/
@[pibase topology T000768]
theorem totallySeparatedSpace_of_functionallyHausdorffSpace_of_stronglyZeroDimensionalSpace
    (X : Type*) [TopologicalSpace X] [FunctionallyHausdorffSpace X]
    [StronglyZeroDimensionalSpace X] :
    TotallySeparatedSpace X := by
  refine ⟨fun a _ b _ hab => ?_⟩
  obtain ⟨f, hfa, hfb⟩ := FunctionallyHausdorffSpace.exists_continuousMap a b hab
  let F : C(X, ℝ) := ⟨fun x => (f x : ℝ), continuous_subtypeVal.comp f.continuous⟩
  let G : C(X, ℝ) := ⟨fun x => (f x : ℝ) - 1,
    (continuous_subtypeVal.comp f.continuous).sub continuous_const⟩
  have hd : Disjoint (F ⁻¹' {0}) (G ⁻¹' {0}) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    simp only [mem_preimage, mem_singleton_iff, F, G, ContinuousMap.coe_mk] at hx hx'
    linarith
  obtain ⟨U, V, hU, hV, hFU, hGV, hUV⟩ := StronglyZeroDimensionalSpace.exists_clopen F G hd
  refine ⟨U, Uᶜ, hU.isOpen, hU.compl.isOpen, hFU (by simp [F, hfa]), ?_, ?_, disjoint_compl_right⟩
  · intro hbU
    have : b ∈ G ⁻¹' {0} := by simp [G, hfb]
    exact Set.disjoint_left.1 hUV hbU (hGV this)
  · intro x _
    exact em (x ∈ U)


end PiBase
