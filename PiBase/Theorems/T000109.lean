module

public import Mathlib
public import PiBase.Properties.UltraconnectedSpace

/-!
# T000109: Ultraconnected ∧ $R_0$ ⇒ Indiscrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Ultraconnected ∧ $R_0$ ⇒ Indiscrete -/
@[pibase topology T000109]
theorem indiscreteTopology_of_ultraconnectedSpace_of_r0Space (X : Type*) [TopologicalSpace X]
    [UltraconnectedSpace X] [R0Space X] :
    IndiscreteTopology X := by
  refine IndiscreteTopology.of_forall_inseparable fun x y ↦ ?_
  obtain ⟨z, hzx, hzy⟩ := UltraconnectedSpace.inter_nonempty _ _ isClosed_closure
    isClosed_closure (singleton_nonempty x).closure (singleton_nonempty y).closure
  rw [← specializes_iff_mem_closure] at hzx hzy
  exact (hzx.trans hzy.symm).antisymm (hzy.trans hzx.symm)


end PiBase
