module

public import Mathlib

/-!
# T000514: Quasi-sober ∧ Hyperconnected ∧ $R_0$ ⇒ Indiscrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Quasi-sober ∧ Hyperconnected ∧ $R_0$ ⇒ Indiscrete -/
@[pibase topology T000514]
theorem indiscreteTopology_of_quasiSober_of_preirreducibleSpace_of_r0Space (X : Type*)
    [TopologicalSpace X] [QuasiSober X] [PreirreducibleSpace X] [R0Space X] :
    IndiscreteTopology X := by
  refine IndiscreteTopology.of_forall_inseparable fun x y ↦ ?_
  have : IrreducibleSpace X := ⟨⟨x⟩⟩
  exact ((genericPoint_specializes x).symm.antisymm (genericPoint_specializes x)).trans
    ((genericPoint_specializes y).symm.antisymm (genericPoint_specializes y)).symm

end PiBase
