module

public import Mathlib
public import PiBase.Properties.HasGenericPoint

/-!
# T000595: Has a generic point ∧ $R_0$ ⇒ Indiscrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a generic point ∧ $R_0$ ⇒ Indiscrete -/
@[pibase topology T000595]
theorem indiscreteTopology_of_hasGenericPoint_of_r0Space (X : Type*) [TopologicalSpace X]
    [HasGenericPoint X] [R0Space X] :
    IndiscreteTopology X := by
  obtain ⟨p, hp⟩ := HasGenericPoint.exists_genericPoint (X := X)
  have h : ∀ y : X, Inseparable p y := fun y ↦ by
    have : p ⤳ y := specializes_iff_mem_closure.2 (by rw [show closure {p} = univ from hp]; trivial)
    exact inseparable_iff_specializes_and.2 ⟨this, this.symm⟩
  exact TopologicalSpace.indiscrete_iff_forall_inseparable.2
    fun x y ↦ (h x).symm.trans (h y)

end PiBase
