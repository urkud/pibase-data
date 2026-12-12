module

public import Mathlib
public import PiBase.Properties.FixedPointProperty

/-!
# T000447: Fixed point property ⇒ $T_0$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Fixed point property ⇒ $T_0$ -/
@[pibase topology T000447]
theorem t0Space_of_fixedPointProperty (X : Type*) [TopologicalSpace X] [FixedPointProperty X] :
    T0Space X := by
  classical
  by_contra hT
  obtain ⟨x, y, hxy, hne⟩ : ∃ x y : X, Inseparable x y ∧ x ≠ y := by
    simpa [t0Space_iff_inseparable] using hT
  have hc : Continuous fun z : X ↦ if z = x then y else x := by
    refine continuous_def.2 fun U hU ↦ ?_
    by_cases hxU : x ∈ U
    · have hyU : y ∈ U := (hxy.mem_open_iff hU).1 hxU
      convert isOpen_univ
      ext z; by_cases hz : z = x <;> simp [hz, hxU, hyU]
    · have hyU : y ∉ U := fun h ↦ hxU ((hxy.mem_open_iff hU).2 h)
      convert isOpen_empty
      ext z; by_cases hz : z = x <;> simp [hz, hxU, hyU]
  obtain ⟨z, hz⟩ := FixedPointProperty.exists_fixed ⟨_, hc⟩
  by_cases h : z = x
  · subst h; simp at hz; exact hne hz.symm
  · simp [h] at hz; exact h hz.symm

end PiBase
