module

public import Mathlib
public import PiBase.Properties.BasicallyDisconnectedSpace
public import PiBase.Properties.StronglyZeroDimensionalSpace

/-!
# T000697: Basically disconnected ⇒ Strongly zero-dimensional
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Basically disconnected ⇒ Strongly zero-dimensional -/
@[pibase topology T000697]
theorem stronglyZeroDimensionalSpace_of_basicallyDisconnectedSpace (X : Type*)
    [TopologicalSpace X] [BasicallyDisconnectedSpace X] :
    StronglyZeroDimensionalSpace X := by
  refine ⟨fun f g hfg ↦ ?_⟩
  let a : C(X, ℝ) := ⟨fun x ↦ |g x| - |f x|, by fun_prop⟩
  let b : C(X, ℝ) := ⟨fun x ↦ |f x| - |g x|, by fun_prop⟩
  have hua : IsOpen {x | 0 < a x} := isOpen_lt continuous_const a.continuous
  have hub : IsOpen {x | 0 < b x} := isOpen_lt continuous_const b.continuous
  have hdisj : Disjoint {x | 0 < a x} {x | 0 < b x} := by
    rw [Set.disjoint_left]
    intro x hx hx'
    simp only [mem_ofPred_eq, a, b, ContinuousMap.coe_mk] at hx hx'
    linarith
  have hA : IsOpen (closure {x | 0 < a x}) := BasicallyDisconnectedSpace.isOpen_closure a
  have hB : IsOpen (closure {x | 0 < b x}) := BasicallyDisconnectedSpace.isOpen_closure b
  have hdisj2 : Disjoint (closure {x | 0 < a x}) (closure {x | 0 < b x}) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    have h1 : Disjoint (closure {x | 0 < a x}) {x | 0 < b x} :=
      hdisj.closure_left hub
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx' _ hA hx
    exact Set.disjoint_left.1 h1 hy hy'
  refine ⟨closure {x | 0 < a x}, closure {x | 0 < b x}, ⟨?_, hA⟩, ⟨?_, hB⟩, ?_, ?_, hdisj2⟩
  · exact isClosed_closure
  · exact isClosed_closure
  · intro x hx
    apply subset_closure
    have hg : g x ≠ 0 := fun h0 ↦ Set.disjoint_left.1 hfg hx h0
    have : f x = 0 := hx
    simp only [mem_ofPred_eq, a, ContinuousMap.coe_mk, this, abs_zero, sub_zero]
    exact abs_pos.2 hg
  · intro x hx
    apply subset_closure
    have hf : f x ≠ 0 := fun h0 ↦ Set.disjoint_left.1 hfg h0 hx
    have : g x = 0 := hx
    simp only [mem_ofPred_eq, b, ContinuousMap.coe_mk, this, abs_zero, sub_zero]
    exact abs_pos.2 hf

end PiBase
