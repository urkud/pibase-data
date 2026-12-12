module

public import Mathlib
public import PiBase.Properties.SymmetrizableSpace

/-!
# T000625: Symmetrizable ⇒ $T_1$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Symmetrizable ⇒ $T_1$ -/
@[pibase topology T000625]
theorem t1Space_of_symmetrizableSpace (X : Type*) [TopologicalSpace X] [SymmetrizableSpace X] :
    T1Space X := by
  obtain ⟨d, h0, h1, h2, hU⟩ := SymmetrizableSpace.exists_symmetric (X := X)
  refine ⟨fun a => ?_⟩
  rw [← isOpen_compl_iff, hU]
  intro x hx
  have hxa : x ≠ a := hx
  have : 0 < d x a := lt_of_le_of_ne (h0 x a) (Ne.symm fun h => hxa ((h1 x a).1 h))
  refine ⟨d x a, this, fun y hy hya => ?_⟩
  rw [mem_singleton_iff] at hya
  subst hya
  exact lt_irrefl _ (show d x _ < d x _ from hy)

end PiBase
