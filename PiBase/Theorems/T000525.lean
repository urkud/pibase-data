module

public import Mathlib
public import PiBase.Properties.CorsonCompactSpace

/-!
# T000525: Separable ∧ Corson compact ⇒ Metrizable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Separable ∧ Corson compact ⇒ Metrizable -/
@[pibase topology T000525]
theorem metrizableSpace_of_separableSpace_of_corsonCompactSpace (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] [CorsonCompactSpace X] :
    TopologicalSpace.MetrizableSpace X := by
  obtain ⟨Γ, f, hf, hsupp⟩ := CorsonCompactSpace.exists_embedding (X := X)
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense X
  set Γ0 := ⋃ d ∈ D, {α | f d α ≠ 0}
  have hΓ0 : Γ0.Countable := hDc.biUnion fun d _ ↦ hsupp d
  have hzero : ∀ x α, α ∉ Γ0 → f x α = 0 := by
    intro x α hα
    have hc : Continuous fun x ↦ f x α := (continuous_apply α).comp hf.continuous
    have hD : D ⊆ {x | f x α = 0} := fun d hd ↦ by_contra fun h ↦ hα (mem_biUnion hd h)
    have := closure_minimal hD (isClosed_eq hc continuous_const)
    rw [hDd.closure_eq] at this
    exact this (mem_univ x)
  let g : X → Γ0 → ℝ := fun x α ↦ f x α
  have hg : Continuous g :=
    continuous_pi fun α ↦ (continuous_apply (α : Γ)).comp hf.continuous
  have hginj : Function.Injective g := by
    intro x y hxy
    apply hf.injective
    funext α
    by_cases hα : α ∈ Γ0
    · exact congr_fun hxy ⟨α, hα⟩
    · rw [hzero x α hα, hzero y α hα]
  have : Countable Γ0 := hΓ0.to_subtype
  exact (hg.isClosedEmbedding hginj).isEmbedding.metrizableSpace

end PiBase
