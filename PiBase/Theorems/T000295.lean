module

public import Mathlib

/-!
# T000295: Has multiple points ⇒ ¬Empty
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has multiple points ⇒ ¬Empty -/
@[pibase topology T000295]
theorem not_isEmpty_of_nontrivial (X : Type*) [TopologicalSpace X] [Nontrivial X] :
    ¬IsEmpty X := by
  intro h
  obtain ⟨x, -⟩ := exists_pair_ne X
  exact h.false x


end PiBase
