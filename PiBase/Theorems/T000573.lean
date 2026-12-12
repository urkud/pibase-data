module

public import Mathlib
public import PiBase.Properties.AlmostDiscreteSpace
public import PiBase.Properties.ScatteredSpace

/-!
# T000573: Almost discrete ⇒ Scattered
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Almost discrete ⇒ Scattered -/
@[pibase topology T000573]
theorem scatteredSpace_of_almostDiscreteSpace (X : Type*) [TopologicalSpace X]
    [AlmostDiscreteSpace X] :
    ScatteredSpace X := by
  obtain ⟨p, hp, hiso⟩ := AlmostDiscreteSpace.exists_point (X := X)
  refine ⟨fun S ⟨x, hx⟩ => ?_⟩
  by_cases hxp : x = p
  · subst hxp
    by_cases h : ∃ y ∈ S, y ≠ x
    · obtain ⟨y, hy, hyx⟩ := h
      exact ⟨y, hy, {y}, hiso y hyx, by simp [hy]⟩
    · push Not at h
      refine ⟨x, hx, univ, isOpen_univ, ?_⟩
      ext z
      simp only [univ_inter, mem_singleton_iff]
      exact ⟨fun hz => h z hz, fun e => e ▸ hx⟩
  · exact ⟨x, hx, {x}, hiso x hxp, by simp [hx]⟩

end PiBase
