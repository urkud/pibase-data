module

public import Mathlib
public import PiBase.Properties.TotallyPathDisconnectedSpace

/-!
# T000049: Totally path disconnected ⇒ $T_1$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Totally path disconnected ⇒ $T_1$ -/
@[pibase topology T000049]
theorem t1Space_of_totallyPathDisconnectedSpace (X : Type*) [TopologicalSpace X]
    [TotallyPathDisconnectedSpace X] :
    T1Space X := by
  refine t1Space_iff_specializes_imp_eq.2 fun x y hxy ↦ ?_
  obtain ⟨γ⟩ := joinedIn_univ.1 (hxy.joinedIn (mem_univ x) (mem_univ y))
  simpa using TotallyPathDisconnectedSpace.eq γ.toContinuousMap 0 1

end PiBase
