module

public import Mathlib
public import PiBase.Properties.FunctionallyHausdorffSpace

/-!
# T000114: $T_{3 \\frac{1}{2}}$ ⇒ Functionally Hausdorff
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_{3 \\frac{1}{2}}$ ⇒ Functionally Hausdorff -/
@[pibase topology T000114]
theorem functionallyHausdorffSpace_of_t35Space (X : Type*) [TopologicalSpace X] [T35Space X] :
    FunctionallyHausdorffSpace X := by
  refine ⟨fun a b hab ↦ ?_⟩
  obtain ⟨f, hf, hfa, hfb⟩ := CompletelyRegularSpace.completely_regular a {b} isClosed_singleton
    (by simpa using hab)
  exact ⟨⟨f, hf⟩, hfa, hfb rfl⟩

end PiBase
