module

public import Mathlib
public import PiBase.Properties.HasIsolatedPoint
public import PiBase.Properties.MeagerSpace

/-!
# T000319: Countable ∧ ¬Has an isolated point ∧ $T_1$ ⇒ Meager
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countable ∧ ¬Has an isolated point ∧ $T_1$ ⇒ Meager -/
@[pibase topology T000319]
theorem meagerSpace_of_countable_of_not_hasIsolatedPoint_of_t1Space (X : Type*)
    [TopologicalSpace X] [Countable X] (h : ¬HasIsolatedPoint X) [T1Space X] :
    MeagerSpace X := by
  refine ⟨?_⟩
  rw [← iUnion_of_singleton]
  refine isMeagre_iUnion fun x ↦ IsNowhereDense.isMeagre ?_
  rw [isClosed_singleton.isNowhereDense_iff, interior_eq_empty_iff_dense_compl]
  exact dense_compl_singleton_iff_not_open.2 fun ho ↦ h ⟨x, ho⟩

end PiBase
