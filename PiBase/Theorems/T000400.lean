module

public import Mathlib
public import PiBase.Properties.StronglyConnectedSpace
public import PiBase.Properties.StronglyZeroDimensionalSpace

/-!
# T000400: Connected ∧ Strongly zero-dimensional ⇒ Strongly connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Connected ∧ Strongly zero-dimensional ⇒ Strongly connected -/
@[pibase topology T000400]
theorem stronglyConnectedSpace_of_preconnectedSpace_of_stronglyZeroDimensionalSpace (X : Type*)
    [TopologicalSpace X] [PreconnectedSpace X] [StronglyZeroDimensionalSpace X] :
    StronglyConnectedSpace X := by
  refine ⟨fun f x y ↦ by_contra fun hxy ↦ ?_⟩
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := StronglyZeroDimensionalSpace.exists_clopen
    (f - ContinuousMap.const X (f x)) (f - ContinuousMap.const X (f y)) (by
      rw [Set.disjoint_left]
      intro z hz hz'
      simp only [mem_preimage, sub_apply, ContinuousMap.const_apply,
        mem_singleton_iff, sub_eq_zero] at hz hz'
      exact hxy (hz.symm.trans hz'))
  have hx : x ∈ U := hxU (by simp)
  have hy : y ∈ V := hyV (by simp)
  have : U = univ := hU.eq_univ ⟨x, hx⟩
  exact Set.disjoint_left.1 hUV (this ▸ mem_univ y) hy

end PiBase
