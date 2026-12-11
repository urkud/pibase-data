module

public import Mathlib
public import PiBase.Properties.StronglyConnectedSpace

/-!
# T000079: Strongly connected ⇒ Connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Strongly connected ⇒ Connected -/
@[pibase topology T000079]
theorem preconnectedSpace_of_stronglyConnectedSpace (X : Type*) [TopologicalSpace X]
    [StronglyConnectedSpace X] :
    PreconnectedSpace X := by
  refine preconnectedSpace_iff_clopen.2 fun s hs ↦ ?_
  rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact .inl h
  refine .inr (eq_univ_of_forall fun y ↦ ?_)
  have hf := StronglyConnectedSpace.eq ⟨(fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ s.boolIndicator,
    continuous_of_discreteTopology.comp ((continuous_boolIndicator_iff_isClopen s).2 hs)⟩ x y
  by_contra hy
  simp [Set.boolIndicator, hx, hy] at hf

end PiBase
