module

public import Mathlib
public import PiBase.Properties.AlmostDiscreteSpace
public import PiBase.Properties.SoberSpace

/-!
# T000605: Almost discrete ⇒ Sober
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Almost discrete ⇒ Sober -/
@[pibase topology T000605]
theorem soberSpace_of_almostDiscreteSpace (X : Type*) [TopologicalSpace X] [AlmostDiscreteSpace X] :
    SoberSpace X := by
  obtain ⟨p, hp, hiso⟩ := AlmostDiscreteSpace.exists_point (X := X)
  have hT0 : T0Space X := by
    refine ⟨fun x y hxy => ?_⟩
    rw [inseparable_iff_forall_isOpen] at hxy
    by_contra hne
    by_cases hx : x = p
    · subst hx
      have := (hxy {y} (hiso y (Ne.symm hne))).2 rfl
      exact hp (by rw [mem_singleton_iff.1 this]; exact hiso y (Ne.symm hne))
    · have := (hxy {x} (hiso x hx)).1 rfl
      exact hne (mem_singleton_iff.1 this).symm
  refine { toQuasiSober := ⟨fun {S} hS hC => ?_⟩, toT0Space := hT0 }
  by_cases hex : ∃ x ∈ S, x ≠ p
  · obtain ⟨x, hxS, hxp⟩ := hex
    refine ⟨x, subset_antisymm (hC.closure_subset_iff.2 (singleton_subset_iff.2 hxS)) ?_⟩
    intro y hy
    rw [mem_closure_iff]
    intro o ho hyo
    obtain ⟨z, hzS, hzo, hzx⟩ := hS.2 o {x} ho (hiso x hxp) ⟨y, hy, hyo⟩ ⟨x, hxS, rfl⟩
    rw [mem_singleton_iff] at hzx
    subst hzx
    exact ⟨z, hzo, rfl⟩
  · push Not at hex
    obtain ⟨x, hx⟩ := hS.1
    have hxp := hex x hx
    subst hxp
    refine ⟨x, subset_antisymm (hC.closure_subset_iff.2 (singleton_subset_iff.2 hx)) ?_⟩
    intro y hy
    rw [hex y hy]
    exact subset_closure rfl

end PiBase
