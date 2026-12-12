module

public import Mathlib

/-!
# Lemmas about spaces where all points but one are isolated
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

variable {X : Type*} [TopologicalSpace X]

/-- If all points except `p` are isolated, then the space is `T₀`. -/
theorem t0Space_of_isOpen_singleton_of_ne (p : X) (hiso : ∀ x ≠ p, IsOpen {x}) : T0Space X := by
  refine ⟨fun x y hxy => ?_⟩
  rw [inseparable_iff_forall_isOpen] at hxy
  by_contra hne
  by_cases hx : x = p
  · subst hx
    have := (hxy {y} (hiso y (Ne.symm hne))).2 rfl
    exact hne (mem_singleton_iff.1 this)
  · have := (hxy {x} (hiso x hx)).1 rfl
    exact hne (mem_singleton_iff.1 this).symm

/-- If all points except `p` are isolated, then the space is quasi-sober. -/
theorem quasiSober_of_isOpen_singleton_of_ne (p : X) (hiso : ∀ x ≠ p, IsOpen {x}) :
    QuasiSober X := by
  refine ⟨fun {S} hS hC => ?_⟩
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
