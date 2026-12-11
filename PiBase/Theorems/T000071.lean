module

public import Mathlib
public import PiBase.Properties.StronglyConnectedSpace

/-!
# T000071: Hyperconnected ⇒ Strongly connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hyperconnected ⇒ Strongly connected -/
@[pibase topology T000071]
theorem stronglyConnectedSpace_of_preirreducibleSpace (X : Type*) [TopologicalSpace X]
    [PreirreducibleSpace X] :
    StronglyConnectedSpace X := by
  refine ⟨fun f x y ↦ ?_⟩
  by_contra h
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation h
  obtain ⟨z, hzu, hzv⟩ := nonempty_preirreducible_inter (hu.preimage f.continuous)
    (hv.preimage f.continuous) ⟨x, hxu⟩ ⟨y, hyv⟩
  exact huv.ne_of_mem hzu hzv rfl

end PiBase
