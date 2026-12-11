module

public import Mathlib

/-!
# T000052: Totally disconnected ∧ Has multiple points ⇒ ¬Connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Totally disconnected ∧ Has multiple points ⇒ ¬Connected -/
@[pibase topology T000052]
theorem not_preconnectedSpace_of_totallyDisconnectedSpace_of_nontrivial (X : Type*)
    [TopologicalSpace X] [TotallyDisconnectedSpace X] [Nontrivial X] :
    ¬PreconnectedSpace X := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact hxy (isPreconnected_univ.subsingleton (mem_univ x) (mem_univ y))

end PiBase
