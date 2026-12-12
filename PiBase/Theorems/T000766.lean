module

public import Mathlib
public import PiBase.Properties.StronglyZeroDimensionalSpace
public import PiBase.Properties.UltranormalSpace

/-!
# T000766: Normal ∧ Strongly zero-dimensional ⇒ Ultranormal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Normal ∧ Strongly zero-dimensional ⇒ Ultranormal -/
@[pibase topology T000766]
theorem ultranormalSpace_of_normalSpace_of_stronglyZeroDimensionalSpace (X : Type*)
    [TopologicalSpace X] [NormalSpace X] [StronglyZeroDimensionalSpace X] :
    UltranormalSpace X := by
  refine ⟨fun A B hA hB hAB => ?_⟩
  obtain ⟨f, hfA, hfB, -⟩ := exists_continuous_zero_one_of_isClosed hA hB hAB
  have hg : Continuous fun x => f x - 1 := f.continuous.sub continuous_const
  refine (StronglyZeroDimensionalSpace.exists_clopen f ⟨_, hg⟩ ?_).imp fun U => Exists.imp
    fun V ⟨hU, hV, h1, h2, h3⟩ => ⟨hU, hV, fun a ha => h1 (by simpa using hfA ha),
      fun b hb => h2 (by simp [hfB hb]), h3⟩
  rw [Set.disjoint_left]
  intro x hx hx'
  simp only [mem_preimage, mem_singleton_iff, ContinuousMap.coe_mk] at hx hx'
  linarith


end PiBase
