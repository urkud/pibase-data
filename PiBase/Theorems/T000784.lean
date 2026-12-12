module

public import Mathlib
public import PiBase.Properties.Alpha1Space
public import PiBase.Properties.SequentiallyDiscreteSpace
public import PiBase.Lemmas.ConvergesTo

/-!
# T000784: Sequentially discrete ⇒ $\alpha_1$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Sequentially discrete ⇒ $\alpha_1$ -/
@[pibase topology T000784]
theorem alpha1Space_of_sequentiallyDiscreteSpace (X : Type*) [TopologicalSpace X]
    [SequentiallyDiscreteSpace X] :
    Alpha1Space X := by
  refine ⟨fun x S hS => ?_⟩
  exfalso
  obtain ⟨u, hu, ht⟩ := (hS 0).exists_injective_tendsto
  obtain ⟨y, hy⟩ := SequentiallyDiscreteSpace.eventually_eq u x ht
  obtain ⟨N, hN⟩ := eventually_atTop.1 hy
  have := hu ((hN N le_rfl).trans (hN (N + 1) (by omega)).symm)
  omega

end PiBase
