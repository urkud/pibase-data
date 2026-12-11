module

public import Mathlib
public import PiBase.Properties.PseudocompactSpace
public import PiBase.Properties.StronglyConnectedSpace

/-!
# T000076: Strongly connected ⇒ Pseudocompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Strongly connected ⇒ Pseudocompact -/
@[pibase topology T000076]
theorem pseudocompactSpace_of_stronglyConnectedSpace (X : Type*) [TopologicalSpace X]
    [StronglyConnectedSpace X] :
    PseudocompactSpace X := by
  refine ⟨fun f ↦ ?_⟩
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x ↦ isEmptyElim x⟩
  · exact ⟨|f x₀|, fun x ↦ (congrArg abs (StronglyConnectedSpace.eq f x x₀)).le⟩

end PiBase
