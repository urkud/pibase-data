module

public import Mathlib
public import PiBase.Properties.RadialSpace

/-!
# T000206: Fréchet Urysohn ⇒ Radial
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Fréchet Urysohn ⇒ Radial -/
@[pibase topology T000206]
theorem radialSpace_of_frechetUrysohnSpace (X : Type*) [TopologicalSpace X]
    [FrechetUrysohnSpace X] :
    RadialSpace X := by
  refine ⟨fun A p hp ↦ ?_⟩
  obtain ⟨u, huA, hu⟩ := mem_closure_iff_seq_limit.1 hp
  refine ⟨ULift ℕ, inferInstance, inferInstance,
    ⟨fun a ↦ ⟨⟨a.down + 1⟩, ULift.down_lt.1 a.down.lt_succ_self⟩⟩, inferInstance,
    fun n ↦ u n.down, fun n ↦ huA _, ?_⟩
  exact hu.comp (ULift.orderIso.{_, 0} (α := ℕ)).tendsto_atTop


end PiBase
