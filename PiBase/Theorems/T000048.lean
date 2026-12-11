module

public import Mathlib
public import PiBase.Properties.FunctionallyHausdorffSpace

/-!
# T000048: Totally separated ⇒ Functionally Hausdorff
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Totally separated ⇒ Functionally Hausdorff -/
@[pibase topology T000048]
theorem functionallyHausdorffSpace_of_totallySeparatedSpace (X : Type*) [TopologicalSpace X]
    [TotallySeparatedSpace X] :
    FunctionallyHausdorffSpace X := by
  refine ⟨fun a b hab ↦ ?_⟩
  obtain ⟨U, hU, haU, hbU⟩ := exists_isClopen_of_totally_separated hab
  refine ⟨⟨(fun b : Bool ↦ if b then 0 else 1) ∘ U.boolIndicator,
    continuous_of_discreteTopology.comp ((continuous_boolIndicator_iff_isClopen U).2 hU)⟩, ?_, ?_⟩
  · simp [Set.boolIndicator, haU]
  · simp [Set.boolIndicator, show b ∉ U from hbU]

end PiBase
