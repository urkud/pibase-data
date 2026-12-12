module

public import Mathlib
public import PiBase.Properties.BasicallyDisconnectedSpace
public import PiBase.Properties.SequentiallyDiscreteSpace
public import PiBase.Lemmas.Cozero

/-!
# T000787: Basically disconnected ∧ $T_{3 \frac{1}{2}}$ ⇒ Sequentially discrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Basically disconnected ∧ $T_{3 \frac{1}{2}}$ ⇒ Sequentially discrete -/
@[pibase topology T000787]
theorem sequentiallyDiscreteSpace_of_basicallyDisconnectedSpace_of_t35Space (X : Type*)
    [TopologicalSpace X] [BasicallyDisconnectedSpace X] [T35Space X] :
    SequentiallyDiscreteSpace X := by
  refine ⟨fun u x hu => ⟨x, ?_⟩⟩
  by_contra h
  obtain ⟨φ, hφ, hne⟩ := extraction_of_frequently_atTop (not_eventually.1 h)
  exact BasicallyDisconnectedSpace.false_of_tendsto_of_ne (hu.comp hφ.tendsto_atTop) hne

end PiBase
