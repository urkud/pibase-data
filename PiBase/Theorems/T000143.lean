module

public import Mathlib
public import PiBase.Properties.DoorSpace

/-!
# T000143: Door ⇒ $T_0$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Door ⇒ $T_0$ -/
@[pibase topology T000143]
theorem t0Space_of_doorSpace (X : Type*) [TopologicalSpace X] [DoorSpace X] :
    T0Space X := by
  refine (t0Space_iff_inseparable X).2 fun x y hxy ↦ ?_
  rcases DoorSpace.isOpen_or_isClosed ({x} : Set X) with h | h
  · exact (((inseparable_iff_forall_isOpen.1 hxy) _ h).1 rfl).symm
  · exact (hxy.specializes.mem_closed h rfl).symm


end PiBase
