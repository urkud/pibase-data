module

public import Mathlib
public import PiBase.Properties.PresimplyConnectedSpace
public import PiBase.Theorems.T000591

/-!
# T000589: Indiscrete ⇒ Simply connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Indiscrete ⇒ Simply connected -/
@[pibase topology T000589]
theorem presimplyConnectedSpace_of_indiscreteTopology (X : Type*) [TopologicalSpace X]
    [IndiscreteTopology X] :
    PresimplyConnectedSpace X := by
  refine ⟨?_⟩
  rcases isEmpty_or_nonempty X with h | ⟨⟨p⟩⟩
  · exact Or.inl h
  · have : HasGenericPoint X := ⟨⟨p, by
      refine eq_univ_of_forall fun y ↦ ?_
      rw [← specializes_iff_mem_closure]
      exact (TopologicalSpace.indiscrete_iff_forall_inseparable.1 ‹_› p y).specializes⟩⟩
    have := contractibleSpace_of_hasGenericPoint X
    exact Or.inr inferInstance

end PiBase
