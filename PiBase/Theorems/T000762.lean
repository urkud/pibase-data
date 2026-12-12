module

public import Mathlib
public import PiBase.Properties.HasIsolatedPoint
public import PiBase.Properties.LocallyEuclideanHalfLine

/-!
# T000762: Locally a Euclidean half-line ⇒ ¬Has an isolated point
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally a Euclidean half-line ⇒ ¬Has an isolated point -/
@[pibase topology T000762]
theorem not_hasIsolatedPoint_of_locallyEuclideanHalfLine (X : Type*) [TopologicalSpace X]
    [LocallyEuclideanHalfLine X] :
    ¬HasIsolatedPoint X := by
  rintro ⟨x, hx⟩
  obtain ⟨U, hU, ⟨e⟩⟩ := LocallyEuclideanHalfLine.exists_nhds x
  have hxU : x ∈ U := mem_of_mem_nhds hU
  have h1 : IsOpen {(⟨x, hxU⟩ : U)} := by
    have : ({(⟨x, hxU⟩ : U)} : Set U) = Subtype.val ⁻¹' {x} := by ext; simp [Subtype.ext_iff]
    rw [this]; exact hx.preimage continuous_subtypeVal
  have h2 : IsOpen {e ⟨x, hxU⟩} := by
    have := e.isOpenMap _ h1
    simpa using this
  obtain ⟨s, hs, hsy⟩ := isOpen_induced_iff.1 h2
  set y := e ⟨x, hxU⟩
  have hy : (y : ℝ) ∈ s := by
    have : y ∈ Subtype.val ⁻¹' s := by rw [hsy]; rfl
    exact this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hs _ hy
  have hmem : (y : ℝ) + ε / 2 ∈ Ici (0 : ℝ) := by
    have := y.2; simp only [mem_Ici] at this ⊢; linarith
  have : (⟨(y : ℝ) + ε / 2, hmem⟩ : Ici (0 : ℝ)) ∈ ({y} : Set _) := by
    rw [← hsy]
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    rw [abs_of_pos (by linarith)]; linarith
  have := congrArg Subtype.val (mem_singleton_iff.1 this)
  simp only at this
  linarith


end PiBase
