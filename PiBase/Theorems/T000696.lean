module

public import Mathlib
public import PiBase.Properties.BasicallyDisconnectedSpace
public import PiBase.Properties.StronglyConnectedSpace

/-!
# T000696: Strongly connected ⇒ Basically disconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Strongly connected ⇒ Basically disconnected -/
@[pibase topology T000696]
theorem basicallyDisconnectedSpace_of_stronglyConnectedSpace (X : Type*) [TopologicalSpace X]
    [StronglyConnectedSpace X] :
    BasicallyDisconnectedSpace X := by
  refine ⟨fun f ↦ ?_⟩
  by_cases h : ∃ x, 0 < f x
  · obtain ⟨x, hx⟩ := h
    have : {x | 0 < f x} = univ := by
      ext y
      simp [StronglyConnectedSpace.eq f y x, hx]
    simp [this]
  · push Not at h
    have : {x | 0 < f x} = ∅ := by
      ext y
      simpa using h y
    simp [this]

end PiBase
