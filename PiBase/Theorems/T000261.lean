module

public import Mathlib
public import PiBase.Properties.GDeltaSpace

/-!
# T000261: Countable ∧ $R_0$ ⇒ $G_\delta$ space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countable ∧ $R_0$ ⇒ $G_\delta$ space -/
@[pibase topology T000261]
theorem gDeltaSpace_of_countable_of_r0Space (X : Type*) [TopologicalSpace X] [Countable X]
    [R0Space X] :
    GDeltaSpace X := by
  refine ⟨fun F hF => ?_⟩
  have hc : (Fᶜ).Countable := (Set.to_countable _)
  have : F = ⋂ y ∈ Fᶜ, (closure {y})ᶜ := by
    ext z
    simp only [mem_iInter, mem_compl_iff]
    constructor
    · intro hz y hy hzy
      exact hy (hF.closure_subset_iff.2 (singleton_subset_iff.2 hz)
        ((specializes_iff_mem_closure.2 hzy).symm.mem_closure))
    · intro h
      by_contra hz
      exact h z hz (subset_closure rfl)
  rw [this]
  exact .biInter hc fun y _ => isClosed_closure.isOpen_compl.isGδ

end PiBase
