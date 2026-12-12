module

public import Mathlib
public import PiBase.Properties.EmbeddableInReal
public import PiBase.Properties.TotallyPathDisconnectedSpace
public import PiBase.Properties.ZeroDimensionalSpace

/-!
# T000232: Totally path disconnected ∧ Embeddable in $\mathbb R$ ⇒ Zero dimensional
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Totally path disconnected ∧ Embeddable in $\mathbb R$ ⇒ Zero dimensional -/
@[pibase topology T000232]
theorem zeroDimensionalSpace_of_totallyPathDisconnectedSpace_of_embeddableInReal (X : Type*)
    [TopologicalSpace X] [TotallyPathDisconnectedSpace X] [EmbeddableInReal X] :
    ZeroDimensionalSpace X := by
  obtain ⟨f, hf⟩ := EmbeddableInReal.exists_embedding (X := X)
  -- the range of `f` contains no nontrivial interval
  have hI : ∀ a b, a < b → ¬Icc a b ⊆ range f := by
    intro a b hab h
    let γ : unitInterval → ℝ := fun t ↦ a + (t : ℝ) * (b - a)
    have hγ : ∀ t, γ t ∈ range f := fun t ↦ h ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
    let g : unitInterval → X := fun t ↦ (hγ t).choose
    have hfg : f ∘ g = γ := funext fun t ↦ (hγ t).choose_spec
    have hg : Continuous g := hf.continuous_iff.2 (by rw [hfg]; fun_prop)
    have := congrArg f (TotallyPathDisconnectedSpace.eq ⟨g, hg⟩ 0 1)
    have h01 : (f ∘ g) 0 = (f ∘ g) 1 := this
    rw [hfg] at h01
    simp [γ] at h01
    linarith
  have hlo : ∀ y ∈ range f, ∀ ε > 0, ∃ c ∈ Ioo (y - ε) y, c ∉ range f := by
    intro y hy ε hε
    by_contra! h
    refine hI (y - ε / 2) y (by linarith) fun z hz ↦ ?_
    rcases hz.2.lt_or_eq with hz' | rfl
    · exact h z ⟨by linarith [hz.1], hz'⟩
    · exact hy
  have hhi : ∀ y ∈ range f, ∀ ε > 0, ∃ c ∈ Ioo y (y + ε), c ∉ range f := by
    intro y hy ε hε
    by_contra! h
    refine hI y (y + ε / 2) (by linarith) fun z hz ↦ ?_
    rcases hz.1.lt_or_eq with hz' | rfl
    · exact h z ⟨hz', by linarith [hz.2]⟩
    · exact hy
  refine ⟨isTopologicalBasis_of_isOpen_of_nhds (fun U hU ↦ hU.isOpen) fun x U hx hU ↦ ?_⟩
  obtain ⟨V, hV, rfl⟩ := hf.isInducing.isOpen_iff.1 hU
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV (f x) hx
  obtain ⟨c₁, hc₁, hc₁f⟩ := hlo (f x) ⟨x, rfl⟩ ε hε
  obtain ⟨c₂, hc₂, hc₂f⟩ := hhi (f x) ⟨x, rfl⟩ ε hε
  have heq : f ⁻¹' Ioo c₁ c₂ = f ⁻¹' Icc c₁ c₂ := by
    ext y
    simp only [mem_preimage, mem_Ioo, mem_Icc]
    refine ⟨fun h ↦ ⟨h.1.le, h.2.le⟩, fun h ↦ ⟨h.1.lt_of_ne ?_, h.2.lt_of_ne ?_⟩⟩
    · rintro rfl; exact hc₁f ⟨y, rfl⟩
    · rintro rfl; exact hc₂f ⟨y, rfl⟩
  refine ⟨f ⁻¹' Ioo c₁ c₂, ⟨?_, isOpen_Ioo.preimage hf.continuous⟩, ⟨hc₁.2, hc₂.1⟩, ?_⟩
  · rw [heq]; exact isClosed_Icc.preimage hf.continuous
  · intro y hy
    apply hεV
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2, hc₁.1, hc₂.2]

end PiBase
